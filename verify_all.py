#!/usr/bin/env python3
"""
Independent exact-rational (fractions.Fraction) verification suite for
ImmuneEscapeHospitalSaturation.lean: 10,000 randomized trials across Parts A, B, C
+ 5 canonical exact witnesses.
"""

from fractions import Fraction as F
import random


def kappa(mu, omega, gamma):
    return gamma / (mu + omega + gamma)


def invasion_r(mu, omega, g1, r1, r2, s12):
    return r2 * (F(1) / r1 + s12 * kappa(mu, omega, g1) * (1 - F(1) / r1))


def crit_escape(mu, omega, g1, r1, r2):
    return (r1 - r2) / (kappa(mu, omega, g1) * r2 * (r1 - 1))


def hosp_r0(beta, mu, g0, gh):
    return beta / (mu + g0 + gh)


def hosp_poly(mu, omega, g0, gh, b, beta, I):
    return (
        (mu + omega) * ((mu + g0) * (1 + b * I) + gh)
        + beta * I * ((mu + omega + g0) * (1 + b * I) + gh)
        - beta * (mu + omega) * (1 + b * I)
    )


def hosp_coeffs(mu, omega, g0, gh, b, beta):
    a2 = beta * b * (mu + omega + g0)
    a1 = (mu + omega) * b * (mu + g0 - beta) + beta * (mu + omega + g0 + gh)
    a0 = (mu + omega) * (mu + g0 + gh - beta)
    return a2, a1, a0


def b_crit(mu, omega, g0, gh):
    return (mu + g0 + gh) * (mu + omega + g0 + gh) / ((mu + omega) * gh)


def hosp_jac_tr_det(mu, omega, g0, gh, b, beta, I):
    d = (1 + b * I) ** 2
    j11 = I * (b * gh / d - beta)
    j12 = -beta * I
    j21 = g0 + gh / d
    j22 = -(mu + omega)
    return j11 + j22, j11 * j22 - j12 * j21


def rand_pos(rng, lo=1, hi=15, den_hi=10):
    return F(rng.randint(lo, hi), rng.randint(1, den_hi))


def rand_unit(rng, den_hi=20):
    d = rng.randint(2, den_hi)
    return F(rng.randint(1, d - 1), d)


def verify_exact_witnesses():
    # Witness 1: Coexistence of less-transmissible immune-escape variant
    mu, om, g = F(1, 20), F(1, 20), F(9, 10)
    assert crit_escape(mu, om, g, F(3), F(2)) == F(5, 18) < F(1, 2)
    assert invasion_r(mu, om, g, F(3), F(2), F(1, 2)) == F(19, 15) > 1
    assert invasion_r(mu, om, g, F(2), F(3), F(0)) == F(3, 2) > 1

    # Witness 2: Asymmetric strain replacement
    assert crit_escape(mu, om, g, F(3), F(2)) == F(5, 18) > F(1, 10)
    assert invasion_r(mu, om, g, F(2), F(3), F(4, 5)) == F(129, 50) > 1
    assert invasion_r(mu, om, g, F(3), F(2), F(1, 10)) == F(59, 75) < 1

    # Witness 3: Sub-threshold hospital backward bifurcation + saddle
    mu3, om3, g03, gh3, b3, beta3 = F(1, 20), F(3, 20), F(3, 20), F(4, 5), F(20), F(12, 17)
    assert hosp_r0(beta3, mu3, g03, gh3) == F(12, 17) < 1
    assert b_crit(mu3, om3, g03, gh3) == F(115, 16) < b3
    assert hosp_poly(mu3, om3, g03, gh3, b3, beta3, F(1, 15)) == 0
    assert hosp_poly(mu3, om3, g03, gh3, b3, beta3, F(5, 28)) == 0
    _, det_lo = hosp_jac_tr_det(mu3, om3, g03, gh3, b3, beta3, F(1, 15))
    _, det_hi = hosp_jac_tr_det(mu3, om3, g03, gh3, b3, beta3, F(5, 28))
    assert det_lo < 0 < det_hi

    # Witness 4: Hopf unstable focus
    mu4, om4, g04, gh4, b4, beta4, I4 = F(1, 20), F(1, 20), F(1, 5), F(4), F(30), F(25, 4), F(1, 50)
    assert hosp_r0(beta4, mu4, g04, gh4) == F(25, 17) > 1
    assert hosp_poly(mu4, om4, g04, gh4, b4, beta4, I4) == 0
    tr4, det4 = hosp_jac_tr_det(mu4, om4, g04, gh4, b4, beta4, I4)
    assert tr4 == F(57, 80) > 0 and det4 == F(89, 640) > 0

    # Witness 5: Universal no-Hopf boundary
    assert gh3 == 4 * (mu3 + om3)


def run_randomized_trials(n_trials: int = 10000):
    rng = random.Random(20261223)
    per_part = n_trials // 3

    # Part A: Multi-strain immune escape (3,333 trials)
    for _ in range(per_part):
        mu = rand_pos(rng, 1, 5, 20)
        om = F(rng.randint(0, 5), 20)
        g1 = rand_pos(rng, 1, 10, 5)
        g2 = rand_pos(rng, 1, 10, 5)
        r2 = 1 + rand_pos(rng, 1, 8, 5)
        r1 = r2 + rand_pos(rng, 1, 8, 5)
        s12 = rand_unit(rng, 15)
        s21 = rand_unit(rng, 15)
        k1, k2 = kappa(mu, om, g1), kappa(mu, om, g2)
        r21 = invasion_r(mu, om, g1, r1, r2, s12)
        r12 = invasion_r(mu, om, g2, r2, r1, s21)
        assert r21 * r12 == (1 + s12 * k1 * (r1 - 1)) * (1 + s21 * k2 * (r2 - 1)) >= 1
        assert not (r21 < 1 and r12 < 1)
        sc = crit_escape(mu, om, g1, r1, r2)
        assert (r21 > 1) == (s12 > sc)
        assert (sc < 1) == (r2 > r1 / (1 + k1 * (r1 - 1)))
        if s12 > sc:
            assert r21 > 1 and r12 > 1

    # Part B: Hospital saturation equilibria & global forward theorem (3,333 trials)
    for _ in range(per_part):
        mu = rand_pos(rng, 1, 5, 20)
        om = F(rng.randint(0, 5), 20)
        g0 = rand_pos(rng, 1, 5, 10)
        gh = rand_pos(rng, 1, 10, 5)
        bc = b_crit(mu, om, g0, gh)
        b_ok = bc * rand_unit(rng, 10)
        dfull = mu + g0 + gh
        beta_sub = dfull * rand_unit(rng, 10)
        I = rand_unit(rng, 25)
        a2, a1, a0 = hosp_coeffs(mu, om, g0, gh, b_ok, beta_sub)
        assert hosp_poly(mu, om, g0, gh, b_ok, beta_sub, I) == a2 * I * I + a1 * I + a0
        assert hosp_poly(mu, om, g0, gh, b_ok, beta_sub, I) > 0
        assert hosp_poly(mu, om, g0, gh, b_ok, dfull, I) > 0
        _, a1_t, a0_t = hosp_coeffs(mu, om, g0, gh, b_ok, dfull)
        assert a0_t == 0 and a1_t == (mu + om) * gh * (bc - b_ok)

    # Part C: Exact Jacobian det = (I/(1+bI))*P'(I) & universal no-Hopf bound (3,334 trials)
    for _ in range(n_trials - 2 * per_part):
        mu = rand_pos(rng, 1, 5, 20)
        om = F(rng.randint(0, 5), 20)
        g0 = rand_pos(rng, 1, 5, 10)
        gh = rand_pos(rng, 1, 10, 5)
        b = rand_pos(rng, 1, 30, 5)
        I = F(1, rng.randint(20, 100))
        num = (mu + om) * ((mu + g0) * (1 + b * I) + gh)
        den = (mu + om) * (1 + b * I) - I * ((mu + om + g0) * (1 + b * I) + gh)
        if den > 0:
            beta = num / den
            assert hosp_poly(mu, om, g0, gh, b, beta, I) == 0
            a2, a1, _ = hosp_coeffs(mu, om, g0, gh, b, beta)
            trJ, detJ = hosp_jac_tr_det(mu, om, g0, gh, b, beta, I)
            assert detJ == (I / (1 + b * I)) * (2 * a2 * I + a1)
            if gh <= 4 * (mu + om):
                assert trJ < 0
            if trJ >= 0:
                assert 4 * (mu + om) < gh and 4 * (mu + om + beta * I) <= gh
        # Direct AM-GM check for every random sample
        gh_safe = 4 * (mu + om) * rand_unit(rng, 10)
        beta_any = rand_pos(rng, 1, 10, 5)
        tr_safe, _ = hosp_jac_tr_det(mu, om, g0, gh_safe, b, beta_any, I)
        assert tr_safe < 0


if __name__ == "__main__":
    verify_exact_witnesses()
    run_randomized_trials(10000)
    print("IMMUNE_HOSPITAL_VERIFY_ALL_PASS (10000 trials + 5 exact witnesses)")
