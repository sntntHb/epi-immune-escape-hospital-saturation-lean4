#!/usr/bin/env python3
"""
Pure-Python (zero external dependencies) vector SVG figure generator for
epi-immune-escape-hospital-saturation-lean4:
  - paper/figures/fig1_immune_escape_phase_diagram.svg
  - paper/figures/fig2_hospital_saturation_bifurcation.svg
  - paper/figures/fig3_hospital_hopf_limit_cycle.svg
"""

import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "paper" / "figures"


def polyline(points, stroke, width=2.3, dash=None):
    pts = " ".join(f"{x:.2f},{y:.2f}" for x, y in points)
    extra = f' stroke-dasharray="{dash}"' if dash else ""
    return f'<polyline points="{pts}" fill="none" stroke="{stroke}" stroke-width="{width}" stroke-linecap="round" stroke-linejoin="round"{extra}/>'


def polygon(points, fill, opacity=0.14):
    pts = " ".join(f"{x:.2f},{y:.2f}" for x, y in points)
    return f'<polygon points="{pts}" fill="{fill}" fill-opacity="{opacity}" stroke="none"/>'


def make_fig1():
    """Figure 1: Two-Strain Immune-Escape Invasion & Coexistence Phase Diagram."""
    W, H = 760, 450
    ml, mr, mt, mb = 78, 30, 44, 62
    pw, ph = W - ml - mr, H - mt - mb
    # Fix R1 = 3, kappa1 = 0.9; x = R2 / R1 in [0.35, 1.45], y = sigma_12 in [0, 1]
    R1, kappa1 = 3.0, 0.9
    xmin, xmax, ymin, ymax = 0.35, 1.45, 0.0, 1.0

    def sx(x):
        return ml + (x - xmin) / (xmax - xmin) * pw

    def sy(y):
        return mt + ph - (y - ymin) / (ymax - ymin) * ph

    elems = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}">',
        '<style>text{font-family:Georgia,"Times New Roman",serif;fill:#1f2937} .sans{font-family:Arial,Helvetica,sans-serif}</style>',
        f'<rect width="{W}" height="{H}" fill="#ffffff"/>',
        f'<text x="{W/2:.1f}" y="26" text-anchor="middle" font-size="15" font-weight="bold">Figure 1: Two-Strain Immune-Escape Invasion &amp; Coexistence Phase Diagram (R_1 = 3, κ_1 = 0.9)</text>',
        f'<rect x="{ml}" y="{mt}" width="{pw}" height="{ph}" fill="#fafafa" stroke="#d1d5db"/>',
    ]

    for xv in [0.4, 0.6, 0.8, 1.0, 1.2, 1.4]:
        px = sx(xv)
        col = "#6b7280" if abs(xv - 1.0) < 1e-9 else "#e5e7eb"
        dash = ' stroke-dasharray="5,4"' if abs(xv - 1.0) < 1e-9 else ""
        elems.append(f'<line x1="{px:.2f}" y1="{mt}" x2="{px:.2f}" y2="{mt+ph}" stroke="{col}" stroke-width="1.1"{dash}/>')
        elems.append(f'<text x="{px:.2f}" y="{mt+ph+20}" text-anchor="middle" font-size="12">{xv:.1f}</text>')
    for yv in [0.0, 0.2, 0.4, 0.6, 0.8, 1.0]:
        py = sy(yv)
        elems.append(f'<line x1="{ml}" y1="{py:.2f}" x2="{ml+pw}" y2="{py:.2f}" stroke="#e5e7eb" stroke-width="0.9"/>')
        elems.append(f'<text x="{ml-10}" y="{py+4:.2f}" text-anchor="end" font-size="12">{yv:.1f}</text>')

    # Coinfection-exclusion floor: R2_min / R1 = 1 / (1 + kappa1*(R1 - 1)) = 1 / 2.8 = 0.35714
    r_floor = 1.0 / (1.0 + kappa1 * (R1 - 1.0))
    # Invasion boundary sigma_12^crit(x) = (1 - x) / (kappa1 * x * (R1 - 1)) for x in [r_floor, 1.0]
    curve_pts = []
    coex_poly = [(sx(r_floor), sy(1.0))]
    for k in range(160):
        x = r_floor + (1.0 - r_floor) * (k / 159.0)
        s = (1.0 - x) / (kappa1 * x * (R1 - 1.0))
        s = max(0.0, min(1.0, s))
        curve_pts.append((sx(x), sy(s)))
        coex_poly.append((sx(x), sy(s)))
    coex_poly.extend([(sx(1.0), sy(0.0)), (sx(1.0), sy(1.0))])
    elems.append(polygon(coex_poly, "#059669", opacity=0.14))
    elems.append(polygon([(sx(1.0), sy(0.0)), (sx(xmax), sy(0.0)), (sx(xmax), sy(1.0)), (sx(1.0), sy(1.0))], "#2563eb", opacity=0.10))
    elems.append(polyline(curve_pts, "#059669", width=2.8))

    # Vertical floor line at r_floor
    elems.append(f'<line x1="{sx(r_floor):.2f}" y1="{mt}" x2="{sx(r_floor):.2f}" y2="{mt+ph}" stroke="#dc2626" stroke-width="1.4" stroke-dasharray="4,3"/>')
    elems.append(f'<text x="{sx(r_floor)+6:.2f}" y="{mt+18}" font-size="10.5" fill="#991b1b" class="sans">Coinfection floor: R_2/R_1 = 5/14</text>')

    # Region labels
    elems.append(f'<text x="{sx(0.56):.1f}" y="{sy(0.18):.1f}" text-anchor="middle" font-size="12" font-weight="bold" fill="#7f1d1d" class="sans">Resident Strain 1 Wins</text>')
    elems.append(f'<text x="{sx(0.56):.1f}" y="{sy(0.11):.1f}" text-anchor="middle" font-size="10.5" fill="#7f1d1d" class="sans">(R_2|1 &lt; 1; variant extinct)</text>')
    elems.append(f'<text x="{sx(0.75):.1f}" y="{sy(0.76):.1f}" text-anchor="middle" font-size="12" font-weight="bold" fill="#065f46" class="sans">Protected Coexistence</text>')
    elems.append(f'<text x="{sx(0.75):.1f}" y="{sy(0.69):.1f}" text-anchor="middle" font-size="10.5" fill="#065f46" class="sans">(R_2|1 &gt; 1 ∧ R_1|2 &gt; 1; never replaces)</text>')
    elems.append(f'<text x="{sx(1.23):.1f}" y="{sy(0.55):.1f}" text-anchor="middle" font-size="12" font-weight="bold" fill="#1e3a8a" class="sans">Variant 2 Invades</text>')
    elems.append(f'<text x="{sx(1.23):.1f}" y="{sy(0.47):.1f}" text-anchor="middle" font-size="10.5" fill="#1e3a8a" class="sans">(Replacement iff σ_21 &lt; σ_21^crit)</text>')

    # Witness 1 marker: R2/R1 = 2/3, sigma_12 = 1/2
    w1x, w1y = sx(2.0 / 3.0), sy(0.5)
    elems.append(f'<circle cx="{w1x:.2f}" cy="{w1y:.2f}" r="5.2" fill="#059669" stroke="#ffffff" stroke-width="1.6"/>')
    elems.append(f'<text x="{w1x+8:.2f}" y="{w1y-8:.2f}" font-size="10.5" fill="#065f46" class="sans">Witness 1: (2/3, 1/2), R_2|1=19/15</text>')

    elems.append(f'<text x="{ml+pw/2:.1f}" y="{H-16}" text-anchor="middle" font-size="13.5" font-weight="bold">Relative Intrinsic Transmissibility, R_2 / R_1</text>')
    elems.append(f'<text x="22" y="{mt+ph/2:.1f}" text-anchor="middle" font-size="13.5" font-weight="bold" transform="rotate(-90 22 {mt+ph/2:.1f})">Immune Escape Against Strain 1, σ_12</text>')
    elems.append('</svg>')
    (FIG_DIR / "fig1_immune_escape_phase_diagram.svg").write_text("\n".join(elems) + "\n", encoding="utf-8", newline="\n")


def solve_hosp_roots(mu, omega, g0, gh, b, r0h):
    dfull = mu + g0 + gh
    beta = r0h * dfull
    a2 = beta * b * (mu + omega + g0)
    a1 = (mu + omega) * b * (mu + g0 - beta) + beta * (mu + omega + g0 + gh)
    a0 = (mu + omega) * (dfull - beta)
    if abs(a2) < 1e-15:
        if abs(a1) < 1e-15:
            return []
        r = -a0 / a1
        return [r] if 0.0 < r < 1.0 else []
    disc = a1 * a1 - 4.0 * a2 * a0
    if disc < 0.0:
        return []
    sd = math.sqrt(max(0.0, disc))
    roots = [r for r in ((-a1 - sd) / (2 * a2), (-a1 + sd) / (2 * a2)) if 1e-12 < r < 1.0 - 1e-12]
    roots.sort()
    return roots


def make_fig2():
    """Figure 2: Hospital-Capacity-Saturation Backward Bifurcation Diagram."""
    mu, omega, g0, gh = 0.05, 0.15, 0.15, 0.80
    bc = (mu + g0 + gh) * (mu + omega + g0 + gh) / ((mu + omega) * gh)  # 115/16 = 7.1875
    W, H = 760, 450
    ml, mr, mt, mb = 78, 30, 44, 62
    pw, ph = W - ml - mr, H - mt - mb
    xmin, xmax, ymin, ymax = 0.55, 1.50, 0.0, 0.36

    def sx(x):
        return ml + (x - xmin) / (xmax - xmin) * pw

    def sy(y):
        return mt + ph - (y - ymin) / (ymax - ymin) * ph

    elems = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}">',
        '<style>text{font-family:Georgia,"Times New Roman",serif;fill:#1f2937} .sans{font-family:Arial,Helvetica,sans-serif}</style>',
        f'<rect width="{W}" height="{H}" fill="#ffffff"/>',
        f'<text x="{W/2:.1f}" y="26" text-anchor="middle" font-size="15" font-weight="bold">Figure 2: Hospital-Capacity-Saturation Backward Bifurcation &amp; Saddle Collapse</text>',
        f'<rect x="{ml}" y="{mt}" width="{pw}" height="{ph}" fill="#fafafa" stroke="#d1d5db"/>',
    ]

    for xv in [0.6, 0.8, 1.0, 1.2, 1.4]:
        px = sx(xv)
        col = "#6b7280" if abs(xv - 1.0) < 1e-9 else "#e5e7eb"
        dash = ' stroke-dasharray="5,4"' if abs(xv - 1.0) < 1e-9 else ""
        elems.append(f'<line x1="{px:.2f}" y1="{mt}" x2="{px:.2f}" y2="{mt+ph}" stroke="{col}" stroke-width="1.2"{dash}/>')
        elems.append(f'<text x="{px:.2f}" y="{mt+ph+20}" text-anchor="middle" font-size="12">{xv:.1f}</text>')
    for yv in [0.0, 0.1, 0.2, 0.3]:
        py = sy(yv)
        elems.append(f'<line x1="{ml}" y1="{py:.2f}" x2="{ml+pw}" y2="{py:.2f}" stroke="#e5e7eb" stroke-width="0.9"/>')
        elems.append(f'<text x="{ml-10}" y="{py+4:.2f}" text-anchor="end" font-size="12">{yv:.1f}</text>')

    # DFE
    elems.append(f'<line x1="{sx(xmin):.2f}" y1="{sy(0):.2f}" x2="{sx(1.0):.2f}" y2="{sy(0):.2f}" stroke="#111827" stroke-width="2.4"/>')
    elems.append(f'<line x1="{sx(1.0):.2f}" y1="{sy(0):.2f}" x2="{sx(xmax):.2f}" y2="{sy(0):.2f}" stroke="#6b7280" stroke-width="1.8" stroke-dasharray="5,4"/>')

    configs = [
        (0.0, "#2563eb", "b = 0 (unlimited hospital capacity; forward)"),
        (bc, "#059669", "b = b_crit = 115/16 (exact forward boundary)"),
        (13.0, "#d97706", "b = 13 (moderate saturation; backward)"),
        (20.0, "#dc2626", "b = 20 (severe saturation; Witness 3)"),
    ]
    for bval, color, _ in configs:
        # Find fold via binary search if bval > bc
        r_sn = 1.0
        i_sn = 0.0
        if bval > bc + 1e-9:
            lo, hi = 0.2, 1.0
            for _ in range(70):
                mid = 0.5 * (lo + hi)
                if len(solve_hosp_roots(mu, omega, g0, gh, bval, mid)) >= 2:
                    hi = mid
                else:
                    lo = mid
            r_sn = hi
            rs = solve_hosp_roots(mu, omega, g0, gh, bval, r_sn)
            i_sn = rs[0] if rs else 0.0
        up_pts, lo_pts = [], []
        if r_sn < 0.9999:
            up_pts.append((sx(r_sn), sy(i_sn)))
            lo_pts.append((sx(r_sn), sy(i_sn)))
            for k in range(1, 100):
                t = (k / 100.0) ** 2
                rv = r_sn + (1.0 - r_sn) * t
                rs = solve_hosp_roots(mu, omega, g0, gh, bval, rv)
                if len(rs) == 2:
                    lo_pts.append((sx(rv), sy(rs[0])))
                    up_pts.append((sx(rv), sy(rs[1])))
            lo_pts.append((sx(1.0), sy(0.0)))
        else:
            up_pts.append((sx(1.0), sy(0.0)))
        for k in range(1, 120):
            rv = 1.0 + (xmax - 1.0) * (k / 119.0)
            rs = solve_hosp_roots(mu, omega, g0, gh, bval, rv)
            if rs and rs[-1] <= ymax:
                up_pts.append((sx(rv), sy(rs[-1])))
        if lo_pts:
            elems.append(polyline(lo_pts, color, width=2.0, dash="6,4"))
        if up_pts:
            elems.append(polyline(up_pts, color, width=2.6))
        if r_sn < 0.9999:
            elems.append(f'<circle cx="{sx(r_sn):.2f}" cy="{sy(i_sn):.2f}" r="3.8" fill="#ffffff" stroke="{color}" stroke-width="2"/>')

    # Witness 3 markers: R0h = 12/17, I_lo = 1/15, I_hi = 5/28
    wx, wy1, wy2 = sx(12.0 / 17.0), sy(1.0 / 15.0), sy(5.0 / 28.0)
    elems.append(f'<line x1="{wx:.2f}" y1="{sy(0):.2f}" x2="{wx:.2f}" y2="{wy2:.2f}" stroke="#991b1b" stroke-width="1" stroke-dasharray="3,3"/>')
    elems.append(f'<circle cx="{wx:.2f}" cy="{wy1:.2f}" r="4.8" fill="#ffffff" stroke="#991b1b" stroke-width="2.2"/>')
    elems.append(f'<circle cx="{wx:.2f}" cy="{wy2:.2f}" r="4.8" fill="#991b1b" stroke="#ffffff" stroke-width="1.3"/>')
    elems.append(f'<text x="{wx+8:.2f}" y="{wy2-8:.2f}" font-size="10.5" fill="#7f1d1d" class="sans">Witness 3 (R_0^hosp=12/17): I+=5/28 (det&gt;0), I-=1/15 (saddle, det&lt;0)</text>')

    lx, ly = ml + 14, mt + 14
    elems.append(f'<rect x="{lx}" y="{ly}" width="320" height="106" rx="5" fill="#ffffff" fill-opacity="0.94" stroke="#d1d5db"/>')
    for idx, (_, color, label) in enumerate(configs):
        yy = ly + 19 + idx * 21
        elems.append(f'<line x1="{lx+12}" y1="{yy}" x2="{lx+38}" y2="{yy}" stroke="{color}" stroke-width="2.5"/>')
        elems.append(f'<text x="{lx+46}" y="{yy+4}" font-size="11" class="sans">{label}</text>')
    elems.append(f'<text x="{lx+12}" y="{ly+99}" font-size="10" fill="#4b5563" class="sans">Solid: upper branch (det J &gt; 0); Dashed: saddle branch (det J &lt; 0)</text>')

    elems.append(f'<text x="{ml+pw/2:.1f}" y="{H-16}" text-anchor="middle" font-size="13.5" font-weight="bold">Full-Capacity Reproduction Number, R_0^hosp</text>')
    elems.append(f'<text x="22" y="{mt+ph/2:.1f}" text-anchor="middle" font-size="13.5" font-weight="bold" transform="rotate(-90 22 {mt+ph/2:.1f})">Endemic Prevalence, I*</text>')
    elems.append('</svg>')
    (FIG_DIR / "fig2_hospital_saturation_bifurcation.svg").write_text("\n".join(elems) + "\n", encoding="utf-8", newline="\n")


def make_fig3():
    """Figure 3: RK4 Nonlinear ODE Limit Cycle at Lean Witness 4 (Hopf Unstable Focus)."""
    mu, om, g0, gh, b, beta = 0.05, 0.05, 0.2, 4.0, 30.0, 6.25
    Istar = 0.02
    Rstar = (g0 + gh / (1.0 + b * Istar)) * Istar / (mu + om)  # 0.54

    def rhs(I, R):
        g = g0 + gh / (1.0 + b * I)
        return beta * (1.0 - I - R) * I - (mu + g) * I, g * I - (mu + om) * R

    # Integrate from near unstable focus (0.024, Rstar) for t in [0, 140]
    I, R = 0.024, Rstar
    dt = 0.005
    ts_pts = []
    phase_pts = []
    n_steps = int(140.0 / dt)
    for k in range(n_steps + 1):
        t = k * dt
        if k % 20 == 0:
            if t <= 120.0:
                ts_pts.append((t, I))
            if t >= 30.0:
                phase_pts.append((I, R))
        k1 = rhs(I, R)
        k2 = rhs(I + 0.5 * dt * k1[0], R + 0.5 * dt * k1[1])
        k3 = rhs(I + 0.5 * dt * k2[0], R + 0.5 * dt * k2[1])
        k4 = rhs(I + dt * k3[0], R + dt * k3[1])
        I += dt * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0]) / 6.0
        R += dt * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1]) / 6.0

    W, H = 820, 420
    elems = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}">',
        '<style>text{font-family:Georgia,"Times New Roman",serif;fill:#1f2937} .sans{font-family:Arial,Helvetica,sans-serif}</style>',
        f'<rect width="{W}" height="{H}" fill="#ffffff"/>',
        f'<text x="{W/2:.1f}" y="25" text-anchor="middle" font-size="14.5" font-weight="bold">Figure 3: Hospital-Saturation Hopf Limit-Cycle Oscillations at Lean Witness 4 (tr J = 57/80 &gt; 0, det J = 89/640 &gt; 0)</text>',
    ]

    # Left panel: Time series I(t)
    ml1, mt1, pw1, ph1 = 64, 52, 330, 295
    xmin1, xmax1, ymin1, ymax1 = 0.0, 120.0, 0.0, 0.65

    def sx1(x):
        return ml1 + (x - xmin1) / (xmax1 - xmin1) * pw1

    def sy1(y):
        return mt1 + ph1 - (y - ymin1) / (ymax1 - ymin1) * ph1

    elems.append(f'<rect x="{ml1}" y="{mt1}" width="{pw1}" height="{ph1}" fill="#fafafa" stroke="#d1d5db"/>')
    elems.append(f'<text x="{ml1+pw1/2:.1f}" y="{mt1-8}" text-anchor="middle" font-size="12.5" font-weight="bold">(A) Periodic Epidemic Waves I(t)</text>')
    for xv in [0, 30, 60, 90, 120]:
        px = sx1(xv)
        elems.append(f'<line x1="{px:.2f}" y1="{mt1}" x2="{px:.2f}" y2="{mt1+ph1}" stroke="#e5e7eb" stroke-width="0.9"/>')
        elems.append(f'<text x="{px:.2f}" y="{mt1+ph1+18}" text-anchor="middle" font-size="11">{xv}</text>')
    for yv in [0.0, 0.2, 0.4, 0.6]:
        py = sy1(yv)
        elems.append(f'<line x1="{ml1}" y1="{py:.2f}" x2="{ml1+pw1}" y2="{py:.2f}" stroke="#e5e7eb" stroke-width="0.9"/>')
        elems.append(f'<text x="{ml1-8}" y="{py+4:.2f}" text-anchor="end" font-size="11">{yv:.1f}</text>')
    elems.append(f'<line x1="{ml1}" y1="{sy1(Istar):.2f}" x2="{ml1+pw1}" y2="{sy1(Istar):.2f}" stroke="#dc2626" stroke-width="1.1" stroke-dasharray="4,3"/>')
    elems.append(polyline([(sx1(t), sy1(iv)) for t, iv in ts_pts], "#1d4ed8", width=2.0))
    elems.append(f'<text x="{ml1+8}" y="{sy1(Istar)-5:.2f}" font-size="10" fill="#991b1b" class="sans">Unstable focus I* = 1/50</text>')
    elems.append(f'<text x="{ml1+pw1/2:.1f}" y="{H-20}" text-anchor="middle" font-size="12.5" font-weight="bold">Time, t</text>')
    elems.append(f'<text x="18" y="{mt1+ph1/2:.1f}" text-anchor="middle" font-size="12.5" font-weight="bold" transform="rotate(-90 18 {mt1+ph1/2:.1f})">Infected Fraction, I(t)</text>')

    # Right panel: Phase portrait (I, R)
    ml2, mt2, pw2, ph2 = 468, 52, 322, 295
    xmin2, xmax2, ymin2, ymax2 = 0.0, 0.65, 0.0, 0.95

    def sx2(x):
        return ml2 + (x - xmin2) / (xmax2 - xmin2) * pw2

    def sy2(y):
        return mt2 + ph2 - (y - ymin2) / (ymax2 - ymin2) * ph2

    elems.append(f'<rect x="{ml2}" y="{mt2}" width="{pw2}" height="{ph2}" fill="#fafafa" stroke="#d1d5db"/>')
    elems.append(f'<text x="{ml2+pw2/2:.1f}" y="{mt2-8}" text-anchor="middle" font-size="12.5" font-weight="bold">(B) Planar (I, R) Limit Cycle</text>')
    for xv in [0.0, 0.2, 0.4, 0.6]:
        px = sx2(xv)
        elems.append(f'<line x1="{px:.2f}" y1="{mt2}" x2="{px:.2f}" y2="{mt2+ph2}" stroke="#e5e7eb" stroke-width="0.9"/>')
        elems.append(f'<text x="{px:.2f}" y="{mt2+ph2+18}" text-anchor="middle" font-size="11">{xv:.1f}</text>')
    for yv in [0.0, 0.3, 0.6, 0.9]:
        py = sy2(yv)
        elems.append(f'<line x1="{ml2}" y1="{py:.2f}" x2="{ml2+pw2}" y2="{py:.2f}" stroke="#e5e7eb" stroke-width="0.9"/>')
        elems.append(f'<text x="{ml2-8}" y="{py+4:.2f}" text-anchor="end" font-size="11">{yv:.1f}</text>')
    elems.append(polyline([(sx2(iv), sy2(rv)) for iv, rv in phase_pts], "#059669", width=2.0))
    elems.append(f'<circle cx="{sx2(Istar):.2f}" cy="{sy2(Rstar):.2f}" r="5" fill="#dc2626" stroke="#ffffff" stroke-width="1.5"/>')
    elems.append(f'<text x="{sx2(Istar)+10:.2f}" y="{sy2(Rstar)+4:.2f}" font-size="10.5" fill="#991b1b" class="sans">Unstable focus (1/50, 27/50)</text>')
    elems.append(f'<text x="{ml2+pw2/2:.1f}" y="{H-20}" text-anchor="middle" font-size="12.5" font-weight="bold">Infected Fraction, I</text>')
    elems.append(f'<text x="415" y="{mt2+ph2/2:.1f}" text-anchor="middle" font-size="12.5" font-weight="bold" transform="rotate(-90 415 {mt2+ph2/2:.1f})">Recovered Fraction, R</text>')
    elems.append('</svg>')
    (FIG_DIR / "fig3_hospital_hopf_limit_cycle.svg").write_text("\n".join(elems) + "\n", encoding="utf-8", newline="\n")


def main():
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    make_fig1()
    make_fig2()
    make_fig3()
    print("IMMUNE_HOSPITAL_FIGURES_OK")


if __name__ == "__main__":
    main()
