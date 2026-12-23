namespace ImmuneEscapeHospitalSaturation

/-! ## Section 1: Core Ordered Field, Exact Rationals `RatQ`, `finSum`, and `normPoly` -/

class OrderedField (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  lt : K → K → Prop
  le : K → K → Prop
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  lt_irrefl : ∀ a : K, ¬ lt a a
  lt_trans : ∀ a b c : K, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b : K, lt a b ∨ a = b ∨ lt b a
  le_iff_lt_or_eq : ∀ a b : K, le a b ↔ lt a b ∨ a = b
  add_lt_add_left : ∀ a b c : K, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b : K, lt zero a → lt zero b → lt zero (mul a b)

section OrderedFieldAlgebra

variable {K : Type u} [OrderedField K]

instance : Zero K := ⟨OrderedField.zero⟩
instance : One K := ⟨OrderedField.one⟩
instance : Add K := ⟨OrderedField.add⟩
instance : Neg K := ⟨OrderedField.neg⟩
instance : Mul K := ⟨OrderedField.mul⟩
instance : Sub K := ⟨fun a b => OrderedField.add a (OrderedField.neg b)⟩
instance : Div K := ⟨fun a b => OrderedField.mul a (OrderedField.inv b)⟩
instance : LT K := ⟨OrderedField.lt⟩
instance : LE K := ⟨OrderedField.le⟩

def ofNatK : Nat → K
  | 0 => 0
  | n + 1 => ofNatK n + 1

def ofIntK : Int → K
  | Int.ofNat n => ofNatK n
  | Int.negSucc n => -(ofNatK (n + 1))

def powK (a : K) : Nat → K
  | 0 => 1
  | n + 1 => powK a n * a

theorem add_assoc' (a b c : K) : (a + b) + c = a + (b + c) := OrderedField.add_assoc a b c
theorem add_comm' (a b : K) : a + b = b + a := OrderedField.add_comm a b
theorem zero_add' (a : K) : 0 + a = a := OrderedField.zero_add a
theorem add_zero' (a : K) : a + 0 = a := by rw [add_comm', zero_add']
theorem neg_add_cancel' (a : K) : -a + a = 0 := OrderedField.add_left_neg a
theorem add_neg_cancel' (a : K) : a + -a = 0 := by rw [add_comm', neg_add_cancel']
theorem sub_eq_add_neg (a b : K) : a - b = a + -b := rfl
theorem sub_self' (a : K) : a - a = 0 := add_neg_cancel' a
theorem mul_assoc' (a b c : K) : (a * b) * c = a * (b * c) := OrderedField.mul_assoc a b c
theorem mul_comm' (a b : K) : a * b = b * a := OrderedField.mul_comm a b
theorem one_mul' (a : K) : 1 * a = a := OrderedField.one_mul a
theorem mul_one' (a : K) : a * 1 = a := by rw [mul_comm', one_mul']
theorem left_distrib' (a b c : K) : a * (b + c) = a * b + a * c := OrderedField.left_distrib a b c
theorem right_distrib' (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm', left_distrib', mul_comm' c a, mul_comm' c b]

theorem add_left_cancel' {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (fun x => -a + x) h
  rw [← add_assoc', ← add_assoc', neg_add_cancel', zero_add', zero_add'] at h1
  exact h1

theorem add_right_cancel' {a b c : K} (h : a + c = b + c) : a = b := by
  apply add_left_cancel' (a := c)
  rw [add_comm' c a, add_comm' c b]
  exact h

theorem zero_mul' (a : K) : (0 : K) * a = 0 := by
  have h : (0 : K) * a + 0 * a = 0 * a + 0 := by rw [← right_distrib', zero_add', add_zero']
  exact add_left_cancel' h

theorem mul_zero' (a : K) : a * (0 : K) = 0 := by rw [mul_comm', zero_mul']

theorem neg_eq_of_add_eq_zero {a b : K} (h : a + b = 0) : -a = b := by
  apply add_left_cancel' (a := a); rw [add_neg_cancel', h]

theorem neg_zero' : -(0 : K) = 0 := neg_eq_of_add_eq_zero (zero_add' 0)
theorem neg_neg' (a : K) : -(-a) = a := neg_eq_of_add_eq_zero (neg_add_cancel' a)

theorem neg_add' (a b : K) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  have h1 : (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
    rw [add_assoc', ← add_assoc' b (-a) (-b), add_comm' b (-a), add_assoc' (-a) b (-b), ← add_assoc']
  rw [h1, add_neg_cancel', add_neg_cancel', zero_add']

theorem neg_mul' (a b : K) : (-a) * b = -(a * b) := by
  symm; apply neg_eq_of_add_eq_zero; rw [← right_distrib', add_neg_cancel', zero_mul']

theorem mul_neg' (a b : K) : a * (-b) = -(a * b) := by rw [mul_comm', neg_mul', mul_comm']
theorem neg_mul_neg' (a b : K) : (-a) * (-b) = a * b := by rw [neg_mul', mul_neg', neg_neg']
theorem mul_sub' (a b c : K) : a * (b - c) = a * b - a * c := by rw [sub_eq_add_neg, left_distrib', mul_neg', sub_eq_add_neg]
theorem sub_mul' (a b c : K) : (a - b) * c = a * c - b * c := by rw [sub_eq_add_neg, right_distrib', neg_mul', sub_eq_add_neg]

theorem mul_inv_cancel' {a : K} (ha : a ≠ 0) : a * OrderedField.inv a = 1 := OrderedField.mul_inv_cancel a ha
theorem inv_mul_cancel' {a : K} (ha : a ≠ 0) : OrderedField.inv a * a = 1 := by rw [mul_comm', mul_inv_cancel' ha]
theorem div_mul_cancel' (a : K) {b : K} (hb : b ≠ 0) : (a / b) * b = a := by
  change (a * OrderedField.inv b) * b = a; rw [mul_assoc', inv_mul_cancel' hb, mul_one']
theorem mul_div_cancel' {b : K} (a : K) (hb : b ≠ 0) : b * (a / b) = a := by rw [mul_comm', div_mul_cancel' a hb]
theorem mul_div_cancel_right' (a : K) {b : K} (hb : b ≠ 0) : (a * b) / b = a := by
  change (a * b) * OrderedField.inv b = a; rw [mul_assoc', mul_inv_cancel' hb, mul_one']

theorem mul_left_cancel' {a b c : K} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : OrderedField.inv a * (a * b) = OrderedField.inv a * (a * c) := congrArg (fun x => OrderedField.inv a * x) h
  rw [← mul_assoc', ← mul_assoc', inv_mul_cancel' ha, one_mul', one_mul'] at h1
  exact h1

theorem le_refl' (a : K) : a ≤ a := (OrderedField.le_iff_lt_or_eq a a).mpr (Or.inr rfl)
theorem le_of_lt' {a b : K} (h : a < b) : a ≤ b := (OrderedField.le_iff_lt_or_eq a b).mpr (Or.inl h)
theorem lt_asymm' {a b : K} (h : a < b) : ¬ b < a := fun hba => OrderedField.lt_irrefl _ (OrderedField.lt_trans _ _ _ h hba)
theorem ne_of_lt' {a b : K} (h : a < b) : a ≠ b := fun heq => OrderedField.lt_irrefl _ (heq ▸ h)
theorem ne_of_gt' {a b : K} (h : b < a) : a ≠ b := fun heq => OrderedField.lt_irrefl _ (heq ▸ h)

theorem le_trans' {a b c : K} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · rcases (OrderedField.le_iff_lt_or_eq b c).mp h2 with h2 | rfl
    · exact le_of_lt' (OrderedField.lt_trans a b c h1 h2)
    · exact le_of_lt' h1
  · exact h2

theorem lt_of_lt_of_le' {a b c : K} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases (OrderedField.le_iff_lt_or_eq b c).mp h2 with h2 | rfl
  · exact OrderedField.lt_trans a b c h1 h2
  · exact h1

theorem lt_of_le_of_lt' {a b c : K} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · exact OrderedField.lt_trans a b c h1 h2
  · exact h2

theorem add_lt_add_right' {a b : K} (c : K) (h : a < b) : a + c < b + c := by
  rw [add_comm' a c, add_comm' b c]; exact OrderedField.add_lt_add_left a b c h

theorem add_le_add_left' {a b : K} (c : K) (h : a ≤ b) : c + a ≤ c + b := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h with hlt | rfl
  · exact le_of_lt' (OrderedField.add_lt_add_left a b c hlt)
  · exact le_refl' _

theorem add_le_add_right' {a b : K} (c : K) (h : a ≤ b) : a + c ≤ b + c := by
  rw [add_comm' a c, add_comm' b c]; exact add_le_add_left' c h

theorem add_le_add' {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans' (add_le_add_right' c h1) (add_le_add_left' b h2)

theorem add_lt_add' {a b c d : K} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  OrderedField.lt_trans _ _ _ (add_lt_add_right' c h1) (OrderedField.add_lt_add_left c d b h2)

theorem add_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add' ha hb; rw [zero_add'] at h; exact h

theorem add_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h1 := add_lt_add_right' b ha; rw [zero_add'] at h1; exact OrderedField.lt_trans 0 b (a + b) hb h1

theorem add_pos_of_pos_of_nonneg' {a b : K} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h1 := add_le_add_left' a hb; rw [add_zero'] at h1; exact lt_of_lt_of_le' ha h1

theorem add_pos_of_nonneg_of_pos' {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [add_comm']; exact add_pos_of_pos_of_nonneg' hb ha

theorem sub_pos_of_lt' {a b : K} (h : a < b) : 0 < b - a := by
  have h1 : -a + a < -a + b := OrderedField.add_lt_add_left a b (-a) h
  rw [neg_add_cancel', add_comm' (-a) b] at h1; exact h1

theorem sub_nonneg_of_le' {a b : K} (h : a ≤ b) : 0 ≤ b - a := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h with hlt | rfl
  · exact le_of_lt' (sub_pos_of_lt' hlt)
  · rw [sub_self']; exact le_refl' 0

theorem lt_of_sub_pos' {a b : K} (h : 0 < b - a) : a < b := by
  have h1 : a + 0 < a + (b - a) := OrderedField.add_lt_add_left 0 (b - a) a h
  rw [add_zero', sub_eq_add_neg, add_comm' b (-a), ← add_assoc', add_neg_cancel', zero_add'] at h1; exact h1

theorem le_of_sub_nonneg' {a b : K} (h : 0 ≤ b - a) : a ≤ b := by
  rcases (OrderedField.le_iff_lt_or_eq 0 (b - a)).mp h with hlt | heq
  · exact le_of_lt' (lt_of_sub_pos' hlt)
  · have h1 : a + 0 = a + (b - a) := congrArg (fun x => a + x) heq
    rw [add_zero', sub_eq_add_neg, add_comm' b (-a), ← add_assoc', add_neg_cancel', zero_add'] at h1
    rw [h1]; exact le_refl' b

theorem neg_pos_of_neg' {a : K} (h : a < 0) : 0 < -a := by
  have h1 := sub_pos_of_lt' h; rw [sub_eq_add_neg, zero_add'] at h1; exact h1

theorem neg_neg_of_pos' {a : K} (h : 0 < a) : -a < 0 := by
  have h1 : -a + 0 < -a + a := OrderedField.add_lt_add_left 0 a (-a) h; rw [add_zero', neg_add_cancel'] at h1; exact h1

theorem mul_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := OrderedField.mul_pos a b ha hb

theorem mul_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rcases (OrderedField.le_iff_lt_or_eq 0 a).mp ha with ha | rfl
  · rcases (OrderedField.le_iff_lt_or_eq 0 b).mp hb with hb | rfl
    · exact le_of_lt' (mul_pos' ha hb)
    · rw [mul_zero']; exact le_refl' 0
  · rw [zero_mul']; exact le_refl' 0

theorem sq_nonneg' (a : K) : 0 ≤ a * a := by
  rcases OrderedField.lt_trichotomy a 0 with hlt | rfl | hgt
  · rw [← neg_mul_neg']; exact le_of_lt' (mul_pos' (neg_pos_of_neg' hlt) (neg_pos_of_neg' hlt))
  · rw [zero_mul']; exact le_refl' 0
  · exact le_of_lt' (mul_pos' hgt hgt)

theorem zero_lt_one' : (0 : K) < 1 := by
  have h : (0 : K) ≤ 1 * 1 := sq_nonneg' 1
  rw [one_mul'] at h
  rcases (OrderedField.le_iff_lt_or_eq 0 1).mp h with hlt | heq
  · exact hlt
  · exact False.elim (OrderedField.zero_ne_one heq)

theorem ofNatK_nonneg (n : Nat) : (0 : K) ≤ ofNatK n := by
  induction n with
  | zero => exact le_refl' 0
  | succ k ih => exact add_nonneg' ih (le_of_lt' zero_lt_one')

theorem ofIntK_nonneg {c : Int} (hc : 0 ≤ c) : (0 : K) ≤ ofIntK c := by
  cases c with
  | ofNat n => exact ofNatK_nonneg n
  | negSucc _ => omega

theorem inv_pos' {a : K} (ha : 0 < a) : 0 < OrderedField.inv a := by
  rcases OrderedField.lt_trichotomy (OrderedField.inv a) 0 with hlt | heq | hgt
  · have hm : 0 < a * (-OrderedField.inv a) := mul_pos' ha (neg_pos_of_neg' hlt)
    rw [mul_neg', mul_inv_cancel' (ne_of_gt' ha)] at hm
    exact False.elim (lt_asymm' (neg_neg_of_pos' zero_lt_one') hm)
  · have h1 := mul_inv_cancel' (ne_of_gt' ha)
    rw [heq, mul_zero'] at h1; exact False.elim (OrderedField.zero_ne_one h1)
  · exact hgt

theorem div_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := mul_pos' ha (inv_pos' hb)
theorem div_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := mul_nonneg' ha (le_of_lt' (inv_pos' hb))

theorem mul_le_mul_of_nonneg_left' {a b c : K} (ha : 0 ≤ a) (hbc : b ≤ c) : a * b ≤ a * c := by
  apply le_of_sub_nonneg'; rw [← mul_sub']; exact mul_nonneg' ha (sub_nonneg_of_le' hbc)

theorem mul_le_mul_of_nonneg_right' {a b c : K} (hc : 0 ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  rw [mul_comm' a c, mul_comm' b c]; exact mul_le_mul_of_nonneg_left' hc hab

theorem mul_lt_mul_of_pos_left' {a b c : K} (ha : 0 < a) (hbc : b < c) : a * b < a * c := by
  apply lt_of_sub_pos'; rw [← mul_sub']; exact mul_pos' ha (sub_pos_of_lt' hbc)

theorem mul_lt_mul_of_pos_right' {a b c : K} (hc : 0 < c) (hab : a < b) : a * c < b * c := by
  rw [mul_comm' a c, mul_comm' b c]; exact mul_lt_mul_of_pos_left' hc hab

theorem div_le_div_iff' {a b c d : K} (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' (mul_pos' hb hd)) h
    have hL : a / b * (b * d) = a * d := by rw [← mul_assoc', div_mul_cancel' a (ne_of_gt' hb)]
    have hR : c / d * (b * d) = c * b := by rw [mul_comm' b d, ← mul_assoc', div_mul_cancel' c (ne_of_gt' hd)]
    rw [hL, hR] at h1; exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' (inv_pos' (mul_pos' hb hd))) h
    have hinv : OrderedField.inv (b * d) = OrderedField.inv b * OrderedField.inv d := by
      apply mul_left_cancel' (a := b * d) (ne_of_gt' (mul_pos' hb hd))
      rw [mul_inv_cancel' (ne_of_gt' (mul_pos' hb hd))]
      calc (1 : K) = (b * OrderedField.inv b) * (d * OrderedField.inv d) := by
            rw [mul_inv_cancel' (ne_of_gt' hb), mul_inv_cancel' (ne_of_gt' hd), one_mul']
        _ = (b * d) * (OrderedField.inv b * OrderedField.inv d) := by
            rw [mul_assoc', ← mul_assoc' (OrderedField.inv b) d, mul_comm' (OrderedField.inv b) d,
                mul_assoc' d, ← mul_assoc']
    rw [hinv] at h1
    have hL : a * d * (OrderedField.inv b * OrderedField.inv d) = a / b := by
      change a * d * (OrderedField.inv b * OrderedField.inv d) = a * OrderedField.inv b
      rw [mul_comm' (OrderedField.inv b), ← mul_assoc', mul_assoc' a d, mul_inv_cancel' (ne_of_gt' hd), mul_one']
    have hR : c * b * (OrderedField.inv b * OrderedField.inv d) = c / d := by
      change c * b * (OrderedField.inv b * OrderedField.inv d) = c * OrderedField.inv d
      rw [← mul_assoc', mul_assoc' c b, mul_inv_cancel' (ne_of_gt' hb), mul_one']
    rw [hL, hR] at h1; exact h1

theorem div_lt_div_iff' {a b c d : K} (hb : 0 < b) (hd : 0 < d) :
    a / b < c / d ↔ a * d < c * b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right' (mul_pos' hb hd) h
    have hL : a / b * (b * d) = a * d := by rw [← mul_assoc', div_mul_cancel' a (ne_of_gt' hb)]
    have hR : c / d * (b * d) = c * b := by rw [mul_comm' b d, ← mul_assoc', div_mul_cancel' c (ne_of_gt' hd)]
    rw [hL, hR] at h1; exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right' (inv_pos' (mul_pos' hb hd)) h
    have hinv : OrderedField.inv (b * d) = OrderedField.inv b * OrderedField.inv d := by
      apply mul_left_cancel' (a := b * d) (ne_of_gt' (mul_pos' hb hd))
      rw [mul_inv_cancel' (ne_of_gt' (mul_pos' hb hd))]
      calc (1 : K) = (b * OrderedField.inv b) * (d * OrderedField.inv d) := by
            rw [mul_inv_cancel' (ne_of_gt' hb), mul_inv_cancel' (ne_of_gt' hd), one_mul']
        _ = (b * d) * (OrderedField.inv b * OrderedField.inv d) := by
            rw [mul_assoc', ← mul_assoc' (OrderedField.inv b) d, mul_comm' (OrderedField.inv b) d,
                mul_assoc' d, ← mul_assoc']
    rw [hinv] at h1
    have hL : a * d * (OrderedField.inv b * OrderedField.inv d) = a / b := by
      change a * d * (OrderedField.inv b * OrderedField.inv d) = a * OrderedField.inv b
      rw [mul_comm' (OrderedField.inv b), ← mul_assoc', mul_assoc' a d, mul_inv_cancel' (ne_of_gt' hd), mul_one']
    have hR : c * b * (OrderedField.inv b * OrderedField.inv d) = c / d := by
      change c * b * (OrderedField.inv b * OrderedField.inv d) = c * OrderedField.inv d
      rw [← mul_assoc', mul_assoc' c b, mul_inv_cancel' (ne_of_gt' hb), mul_one']
    rw [hL, hR] at h1; exact h1

theorem div_div_div' {a b c d : K} (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a / b) / (c / d) = (a * d) / (b * c) := by
  have hbc : b * c ≠ 0 := fun h => by
    have h1 : OrderedField.inv b * (b * c) = OrderedField.inv b * 0 := congrArg (fun x => OrderedField.inv b * x) h
    rw [← mul_assoc', inv_mul_cancel' hb, one_mul', mul_zero'] at h1; exact hc h1
  have hcd : c / d ≠ 0 := fun h => by
    have h1 : (c / d) * d = 0 * d := congrArg (fun x => x * d) h
    rw [div_mul_cancel' c hd, zero_mul'] at h1; exact hc h1
  apply mul_left_cancel' (a := (c / d) * (b * c)) (fun h => by
    have h1 : OrderedField.inv (c / d) * ((c / d) * (b * c)) = OrderedField.inv (c / d) * 0 :=
      congrArg (fun x => OrderedField.inv (c / d) * x) h
    rw [← mul_assoc', inv_mul_cancel' hcd, one_mul', mul_zero'] at h1; exact hbc h1)
  have hL : (c / d) * (b * c) * ((a / b) / (c / d)) = (a * c) * b / b := by
    rw [mul_comm' (c / d) (b * c), mul_assoc', mul_div_cancel' (a / b) hcd,
        mul_comm' b c, mul_assoc', mul_div_cancel' a hb, mul_div_cancel_right' _ hb, mul_comm' c a]
  have hR : (c / d) * (b * c) * ((a * d) / (b * c)) = a * c := by
    rw [mul_assoc', mul_div_cancel' (a * d) hbc, mul_comm' a d, ← mul_assoc',
        div_mul_cancel' c hd, mul_comm' c a]
  rw [hL, hR, mul_div_cancel_right' _ hb]

theorem powK_pos {a : K} (ha : 0 < a) : ∀ t : Nat, 0 < powK a t
  | 0 => zero_lt_one'
  | n + 1 => mul_pos' (powK_pos ha n) ha

theorem powK_lt_powK {a b : K} (ha : 0 < a) (hab : a < b) : ∀ t : Nat, 0 < t → powK a t < powK b t
  | 0, h => False.elim (Nat.lt_irrefl 0 h)
  | 1, _ => by simp only [powK, one_mul']; exact hab
  | n + 2, _ => by
    have ih := powK_lt_powK ha hab (n + 1) (Nat.succ_pos n)
    have hb : 0 < b := OrderedField.lt_trans 0 a b ha hab
    simp only [powK]
    exact OrderedField.lt_trans _ _ _
      (mul_lt_mul_of_pos_right' ha ih)
      (mul_lt_mul_of_pos_left' (powK_pos hb (n + 1)) hab)

theorem ofIntK_add (a b : Int) : (ofIntK (a + b) : K) = ofIntK a + ofIntK b := by
  have hnat : ∀ m n : Nat, (ofNatK (m + n) : K) = ofNatK m + ofNatK n := by
    intro m n; induction n with
    | zero => simp [ofNatK, add_zero']
    | succ k ih => show ofNatK (m + k) + 1 = ofNatK m + (ofNatK k + 1); rw [ih, add_assoc']
  have hsub : ∀ m n : Nat, (ofIntK (Int.subNatNat m n) : K) = ofNatK m - ofNatK n := by
    intro m n; unfold Int.subNatNat
    cases h : n - m with
    | zero =>
      have hmn : m - n + n = m := Nat.sub_add_cancel (Nat.le_of_sub_eq_zero h)
      change (ofNatK (m - n) : K) = ofNatK m - ofNatK n
      apply add_right_cancel' (c := ofNatK n)
      rw [← hnat, hmn, sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero']
    | succ k =>
      have hmn : m + (k + 1) = n := by omega
      change -(ofNatK (k + 1) : K) = ofNatK m - ofNatK n
      apply add_right_cancel' (c := ofNatK n)
      rw [← hmn, hnat m (k + 1), add_comm' (ofNatK m) (ofNatK (k + 1)), ← add_assoc',
          neg_add_cancel', zero_add', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero']
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact hnat m n
    | negSucc n => exact hsub m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      show (ofIntK (Int.subNatNat n (m + 1)) : K) = -(ofNatK (m + 1)) + ofNatK n
      rw [hsub n (m + 1), sub_eq_add_neg, add_comm']
    | negSucc n =>
      show -(ofNatK (m + n + 1 + 1) : K) = -(ofNatK (m + 1)) + -(ofNatK (n + 1))
      have h1 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h1, hnat, neg_add']

theorem ofIntK_neg (a : Int) : (ofIntK (-a) : K) = -(ofIntK a) := by
  symm; apply neg_eq_of_add_eq_zero; rw [← ofIntK_add]; rw [Int.add_right_neg]; rfl

theorem ofIntK_mul (a b : Int) : (ofIntK (a * b) : K) = ofIntK a * ofIntK b := by
  have hnat : ∀ m n : Nat, (ofNatK (m * n) : K) = ofNatK m * ofNatK n := by
    intro m n; induction n with
    | zero => simp [ofNatK, mul_zero']
    | succ k ih =>
      rw [Nat.mul_succ]
      have hadd : (ofNatK (m * k + m) : K) = ofNatK (m * k) + ofNatK m :=
        ofIntK_add (Int.ofNat (m * k)) (Int.ofNat m)
      rw [hadd, ih]; show ofNatK m * ofNatK k + ofNatK m = ofNatK m * (ofNatK k + 1)
      rw [left_distrib', mul_one']
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact hnat m n
    | negSucc n =>
      have h1 : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        show Int.negOfNat (m * (n + 1)) = -(Int.ofNat (m * (n + 1))); cases m * (n + 1) <;> rfl
      rw [h1, ofIntK_neg]; show -(ofNatK (m * (n + 1)) : K) = ofNatK m * -(ofNatK (n + 1))
      rw [hnat, mul_neg']
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h1 : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        show Int.negOfNat ((m + 1) * n) = -(Int.ofNat ((m + 1) * n)); cases (m + 1) * n <;> rfl
      rw [h1, ofIntK_neg]; show -(ofNatK ((m + 1) * n) : K) = -(ofNatK (m + 1)) * ofNatK n
      rw [hnat, neg_mul']
    | negSucc n =>
      show (ofNatK ((m + 1) * (n + 1)) : K) = -(ofNatK (m + 1)) * -(ofNatK (n + 1))
      rw [hnat, neg_mul_neg']

/-! ### Exact Rational Field `RatQ` -/

structure RawQ where
  num : Int
  den : Nat
  den_pos : 0 < den

def ratEq (a b : RawQ) : Prop := a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

private theorem int_ofNat_pos {n : Nat} (h : 0 < n) : (0 : Int) < Int.ofNat n := Int.natCast_pos.mpr h
private theorem int_natAbs_pos {x : Int} (h : x > 0) : Int.ofNat x.natAbs = x := Int.natAbs_of_nonneg (Int.le_of_lt h)
private theorem int_natAbs_neg {x : Int} (h : x < 0) : Int.ofNat x.natAbs = -x := by
  have h1 : Int.ofNat (-x).natAbs = -x := Int.natAbs_of_nonneg (by omega)
  rw [Int.natAbs_neg] at h1; exact h1

theorem ratEq_trans {a b c : RawQ} (h1 : ratEq a b) (h2 : ratEq b c) : ratEq a c := by
  unfold ratEq at *
  have hb : Int.ofNat b.den ≠ 0 := Int.ne_of_gt (int_ofNat_pos b.den_pos)
  have hmul : a.num * Int.ofNat c.den * Int.ofNat b.den = c.num * Int.ofNat a.den * Int.ofNat b.den := by
    calc a.num * Int.ofNat c.den * Int.ofNat b.den
        = (a.num * Int.ofNat b.den) * Int.ofNat c.den := by ac_rfl
      _ = (b.num * Int.ofNat a.den) * Int.ofNat c.den := by rw [h1]
      _ = (b.num * Int.ofNat c.den) * Int.ofNat a.den := by ac_rfl
      _ = (c.num * Int.ofNat b.den) * Int.ofNat a.den := by rw [h2]
      _ = c.num * Int.ofNat a.den * Int.ofNat b.den := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance ratSetoid : Setoid RawQ where
  r := ratEq
  iseqv := ⟨fun _ => rfl, fun h => h.symm, ratEq_trans⟩

def RatQ : Type := Quotient ratSetoid
def mkQ (n : Int) (d : Nat) (hd : 0 < d := by decide) : RatQ := Quotient.mk ratSetoid ⟨n, d, hd⟩

def rawAdd (a b : RawQ) : RawQ := ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def rawNeg (a : RawQ) : RawQ := ⟨-a.num, a.den, a.den_pos⟩
def rawMul (a b : RawQ) : RawQ := ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def rawInv (a : RawQ) : RawQ :=
  if h : a.num > 0 then ⟨Int.ofNat a.den, a.num.natAbs, by omega⟩
  else if h2 : a.num < 0 then ⟨-Int.ofNat a.den, a.num.natAbs, by omega⟩
  else ⟨0, 1, by decide⟩
def rawLt (a b : RawQ) : Prop := a.num * Int.ofNat b.den < b.num * Int.ofNat a.den
def rawLe (a b : RawQ) : Prop := a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

private theorem ratAdd_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    ratEq (rawAdd a₁ b₁) (rawAdd a₂ b₂) := by
  unfold ratEq rawAdd at *; dsimp only
  have hcast : ∀ x y : Nat, Int.ofNat (x * y) = Int.ofNat x * Int.ofNat y := fun _ _ => rfl
  rw [hcast, hcast, Int.add_mul, Int.add_mul]
  have t1 : a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (a₁.num * Int.ofNat a₂.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by ac_rfl
      _ = (a₂.num * Int.ofNat a₁.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by rw [ha]
      _ = a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  have t2 : b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (b₁.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by ac_rfl
      _ = (b₂.num * Int.ofNat b₁.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by rw [hb]
      _ = b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  rw [t1, t2]

private theorem ratNeg_resp (a₁ a₂ : RawQ) (ha : ratEq a₁ a₂) : ratEq (rawNeg a₁) (rawNeg a₂) := by
  unfold ratEq rawNeg at *; dsimp only; rw [Int.neg_mul, Int.neg_mul, ha]

private theorem ratMul_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    ratEq (rawMul a₁ b₁) (rawMul a₂ b₂) := by
  unfold ratEq rawMul at *; dsimp only
  have hcast : ∀ x y : Nat, Int.ofNat (x * y) = Int.ofNat x * Int.ofNat y := fun _ _ => rfl
  rw [hcast, hcast]
  calc a₁.num * b₁.num * (Int.ofNat a₂.den * Int.ofNat b₂.den)
      = (a₁.num * Int.ofNat a₂.den) * (b₁.num * Int.ofNat b₂.den) := by ac_rfl
    _ = (a₂.num * Int.ofNat a₁.den) * (b₂.num * Int.ofNat b₁.den) := by rw [ha, hb]
    _ = a₂.num * b₂.num * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl

private theorem ratInv_resp (a₁ a₂ : RawQ) (ha : ratEq a₁ a₂) : ratEq (rawInv a₁) (rawInv a₂) := by
  unfold ratEq at ha
  have hd1 := int_ofNat_pos a₁.den_pos; have hd2 := int_ofNat_pos a₂.den_pos
  unfold rawInv ratEq
  by_cases h1 : a₁.num > 0
  · have h2 : a₂.num > 0 := by
      have hm := Int.mul_pos h1 hd2; rw [ha] at hm
      exact Classical.byContradiction fun hle => by
        have : a₂.num * Int.ofNat a₁.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hd1)
        omega
    simp only [h1, h2, ↓reduceDIte]
    rw [int_natAbs_pos h1, int_natAbs_pos h2, Int.mul_comm (Int.ofNat a₁.den), Int.mul_comm (Int.ofNat a₂.den), ha]
  · by_cases h1' : a₁.num < 0
    · have h2 : ¬ a₂.num > 0 := fun hp => by
        have := Int.mul_neg_of_neg_of_pos h1' hd2; have := Int.mul_pos hp hd1; omega
      have h2' : a₂.num < 0 := by
        have hm := Int.mul_neg_of_neg_of_pos h1' hd2; rw [ha] at hm
        exact Classical.byContradiction fun hge => by
          have : 0 ≤ a₂.num * Int.ofNat a₁.den := Int.mul_nonneg (by omega) (Int.le_of_lt hd1)
          omega
      simp only [h1, h1', h2, h2', ↓reduceDIte]
      rw [int_natAbs_neg h1', int_natAbs_neg h2', Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.mul_neg,
          Int.neg_neg, Int.neg_neg, Int.mul_comm (Int.ofNat a₁.den), Int.mul_comm (Int.ofNat a₂.den), ha]
    · have hz1 : a₁.num = 0 := by omega
      have hz2 : a₂.num = 0 := by
        rw [hz1, Int.zero_mul] at ha
        exact (Int.mul_eq_zero.mp ha.symm).resolve_right (Int.ne_of_gt hd1)
      have h2 : ¬ a₂.num > 0 := by omega
      have h2' : ¬ a₂.num < 0 := by omega
      simp only [h1, h1', h2, h2', ↓reduceDIte]

private theorem ratLt_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    rawLt a₁ b₁ = rawLt a₂ b₂ := by
  unfold ratEq rawLt at *; apply propext
  have h12 := Int.mul_pos (int_ofNat_pos a₂.den_pos) (int_ofNat_pos b₂.den_pos)
  have h21 := Int.mul_pos (int_ofNat_pos a₁.den_pos) (int_ofNat_pos b₁.den_pos)
  have hL : a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (a₁.num * Int.ofNat a₂.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by ac_rfl
      _ = (a₂.num * Int.ofNat a₁.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by rw [ha]
      _ = a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  have hR : b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (b₁.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by ac_rfl
      _ = (b₂.num * Int.ofNat b₁.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by rw [hb]
      _ = b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  constructor
  · intro h; have hm := Int.mul_lt_mul_of_pos_right h h12; rw [hL, hR] at hm
    exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt h21)
  · intro h; have hm := Int.mul_lt_mul_of_pos_right h h21; rw [← hL, ← hR] at hm
    exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt h12)

private theorem ratLe_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    rawLe a₁ b₁ = rawLe a₂ b₂ := by
  have hlt := ratLt_resp a₁ a₂ b₁ b₂ ha hb
  have heq : ratEq a₁ b₁ = ratEq a₂ b₂ := propext ⟨
    fun h => ratEq_trans ha.symm (ratEq_trans h hb),
    fun h => ratEq_trans ha (ratEq_trans h hb.symm)⟩
  have h1 : rawLe a₁ b₁ ↔ rawLt a₁ b₁ ∨ ratEq a₁ b₁ := by unfold rawLe rawLt ratEq; omega
  have h2 : rawLe a₂ b₂ ↔ rawLt a₂ b₂ ∨ ratEq a₂ b₂ := by unfold rawLe rawLt ratEq; omega
  exact propext (by rw [h1, h2, hlt, heq])

instance : OrderedField RatQ where
  zero := mkQ 0 1
  one := mkQ 1 1
  add := Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (rawAdd a b)) (fun _ _ _ _ ha hb => Quotient.sound (ratAdd_resp _ _ _ _ ha hb))
  neg := Quotient.lift (fun a => Quotient.mk ratSetoid (rawNeg a)) (fun _ _ ha => Quotient.sound (ratNeg_resp _ _ ha))
  mul := Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (rawMul a b)) (fun _ _ _ _ ha hb => Quotient.sound (ratMul_resp _ _ _ _ ha hb))
  inv := Quotient.lift (fun a => Quotient.mk ratSetoid (rawInv a)) (fun _ _ ha => Quotient.sound (ratInv_resp _ _ ha))
  lt := Quotient.lift₂ rawLt (fun _ _ _ _ ha hb => ratLt_resp _ _ _ _ ha hb)
  le := Quotient.lift₂ rawLe (fun _ _ _ _ ha hb => ratLe_resp _ _ _ _ ha hb)
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul]
    have t1 : x.num * Int.ofNat y.den * Int.ofNat z.den * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
              x.num * (Int.ofNat y.den * Int.ofNat z.den) * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by ac_rfl
    have t2 : y.num * Int.ofNat x.den * Int.ofNat z.den * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
              y.num * Int.ofNat z.den * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by ac_rfl
    have t3 : z.num * (Int.ofNat x.den * Int.ofNat y.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
              z.num * Int.ofNat y.den * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by ac_rfl
    rw [t1, t2, t3, Int.add_assoc]
  add_comm a b := Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul]
    have t1 : x.num * Int.ofNat y.den * (Int.ofNat y.den * Int.ofNat x.den) =
              x.num * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat y.den) := by ac_rfl
    have t2 : y.num * Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat x.den) =
              y.num * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den) := by ac_rfl
    rw [t1, t2, Int.add_comm]
  zero_add a := Quotient.inductionOn a fun x => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd; dsimp only
    rw [Int.zero_mul, Int.zero_add, Nat.one_mul]; change x.num * 1 * Int.ofNat x.den = x.num * Int.ofNat x.den; rw [Int.mul_one]
  add_left_neg a := Quotient.inductionOn a fun x => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd rawNeg; dsimp only
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast]; ac_rfl
  mul_comm a b := Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast]; ac_rfl
  one_mul a := Quotient.inductionOn a fun x => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul; dsimp only; simp only [Int.one_mul, Nat.one_mul]
  left_distrib a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd rawMul; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul, Int.mul_add]
    have t1 : x.num * (y.num * Int.ofNat z.den) * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den)) =
              x.num * y.num * (Int.ofNat x.den * Int.ofNat z.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) := by ac_rfl
    have t2 : x.num * (z.num * Int.ofNat y.den) * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den)) =
              x.num * z.num * (Int.ofNat x.den * Int.ofNat y.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) := by ac_rfl
    rw [t1, t2]
  zero_ne_one := fun h => by
    have he : (0 : Int) * 1 = 1 * 1 := Quotient.exact h
    omega
  mul_inv_cancel a ha := Quotient.inductionOn a (fun x hx => by
    have hnz : x.num ≠ 0 := fun hz => hx (Quotient.sound (by change ratEq _ _; unfold ratEq; dsimp only; rw [hz, Int.zero_mul, Int.zero_mul]))
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul rawInv
    by_cases hp : x.num > 0
    · simp only [hp, ↓reduceDIte]
      have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
      rw [hcast, int_natAbs_pos hp, Int.one_mul]; change x.num * Int.ofNat x.den * 1 = Int.ofNat x.den * x.num
      rw [Int.mul_one, Int.mul_comm]
    · have hn : x.num < 0 := by omega
      simp only [hp, hn, ↓reduceDIte]
      have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
      rw [hcast, int_natAbs_neg hn, Int.one_mul]; change x.num * (-Int.ofNat x.den) * 1 = Int.ofNat x.den * (-x.num)
      rw [Int.mul_one, Int.mul_neg, Int.mul_neg, Int.mul_comm]) ha
  lt_irrefl a := Quotient.inductionOn a fun x => by show ¬ rawLt x x; unfold rawLt; omega
  lt_trans a b c := Quotient.inductionOn₃ a b c fun x y z h1 h2 => by
    change rawLt x y at h1; change rawLt y z at h2; change rawLt x z; unfold rawLt at *
    have hdx := int_ofNat_pos x.den_pos; have hdy := int_ofNat_pos y.den_pos; have hdz := int_ofNat_pos z.den_pos
    have m1 := Int.mul_lt_mul_of_pos_right h1 hdz
    have m2 := Int.mul_lt_mul_of_pos_right h2 hdx
    have hmid : y.num * Int.ofNat x.den * Int.ofNat z.den = y.num * Int.ofNat z.den * Int.ofNat x.den := by ac_rfl
    rw [hmid] at m1; have m3 := Int.lt_trans m1 m2
    have hL : x.num * Int.ofNat y.den * Int.ofNat z.den = x.num * Int.ofNat z.den * Int.ofNat y.den := by ac_rfl
    have hR : z.num * Int.ofNat y.den * Int.ofNat x.den = z.num * Int.ofNat x.den * Int.ofNat y.den := by ac_rfl
    rw [hL, hR] at m3; exact Int.lt_of_mul_lt_mul_right m3 (Int.le_of_lt hdy)
  lt_trichotomy a b := Quotient.inductionOn₂ a b fun x y => by
    change rawLt x y ∨ Quotient.mk ratSetoid x = Quotient.mk ratSetoid y ∨ rawLt y x; unfold rawLt
    rcases Int.lt_trichotomy (x.num * Int.ofNat y.den) (y.num * Int.ofNat x.den) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Quotient.sound h))
    · exact Or.inr (Or.inr h)
  le_iff_lt_or_eq a b := Quotient.inductionOn₂ a b fun x y => by
    change rawLe x y ↔ rawLt x y ∨ Quotient.mk ratSetoid x = Quotient.mk ratSetoid y
    constructor
    · intro h; unfold rawLe at h
      rcases Int.lt_or_eq_of_le h with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr (Quotient.sound heq)
    · intro h; unfold rawLe
      rcases h with hlt | heq
      · exact Int.le_of_lt hlt
      · exact Int.le_of_eq (Quotient.exact heq)
  add_lt_add_left a b c := Quotient.inductionOn₃ a b c fun x y z h => by
    change rawLt x y at h; change rawLt (rawAdd z x) (rawAdd z y); unfold rawLt rawAdd at *; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul]
    have hdz := int_ofNat_pos z.den_pos
    have hm := Int.mul_lt_mul_of_pos_right h (Int.mul_pos hdz hdz)
    have h1 : z.num * Int.ofNat x.den * (Int.ofNat z.den * Int.ofNat y.den) =
              z.num * Int.ofNat y.den * (Int.ofNat z.den * Int.ofNat x.den) := by ac_rfl
    have h2 : x.num * Int.ofNat z.den * (Int.ofNat z.den * Int.ofNat y.den) =
              x.num * Int.ofNat y.den * (Int.ofNat z.den * Int.ofNat z.den) := by ac_rfl
    have h3 : y.num * Int.ofNat z.den * (Int.ofNat z.den * Int.ofNat x.den) =
              y.num * Int.ofNat x.den * (Int.ofNat z.den * Int.ofNat z.den) := by ac_rfl
    rw [h1, h2, h3]; exact Int.add_lt_add_left hm _
  mul_pos a b := Quotient.inductionOn₂ a b fun x y hx hy => by
    change rawLt ⟨0, 1, by decide⟩ x at hx; change rawLt ⟨0, 1, by decide⟩ y at hy
    change rawLt ⟨0, 1, by decide⟩ (rawMul x y); unfold rawLt rawMul at *; dsimp only at *
    change 0 * Int.ofNat x.den < x.num * 1 at hx; change 0 * Int.ofNat y.den < y.num * 1 at hy
    change 0 * Int.ofNat (x.den * y.den) < x.num * y.num * 1
    rw [Int.zero_mul, Int.mul_one] at hx hy ⊢; exact Int.mul_pos hx hy

theorem mkQ_eq_iff (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb = mkQ c d hd ↔ a * Int.ofNat d = c * Int.ofNat b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem mkQ_lt_iff (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb < mkQ c d hd ↔ a * Int.ofNat d < c * Int.ofNat b := Iff.rfl

theorem mkQ_le_iff (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb ≤ mkQ c d hd ↔ a * Int.ofNat d ≤ c * Int.ofNat b := Iff.rfl

theorem mkQ_add_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * Int.ofNat d + c * Int.ofNat b) * Int.ofNat f = e * Int.ofNat (b * d)) :
    mkQ a b hb + mkQ c d hd = mkQ e f hf := Quotient.sound h

theorem mkQ_sub_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * Int.ofNat d - c * Int.ofNat b) * Int.ofNat f = e * Int.ofNat (b * d)) :
    mkQ a b hb - mkQ c d hd = mkQ e f hf := by
  change mkQ (a * Int.ofNat d + (-c) * Int.ofNat b) (b * d) (Nat.mul_pos hb hd) = mkQ e f hf
  rw [mkQ_eq_iff, Int.neg_mul]; exact h

theorem mkQ_mul_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * c) * Int.ofNat f = e * Int.ofNat (b * d)) :
    mkQ a b hb * mkQ c d hd = mkQ e f hf := Quotient.sound h

theorem mkQ_div_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (hc : 0 < c) (h : (a * Int.ofNat d) * Int.ofNat f = e * (c * Int.ofNat b)) :
    mkQ a b hb / mkQ c d hd = mkQ e f hf := by
  have hne : mkQ c d hd ≠ 0 := ne_of_gt' ((mkQ_lt_iff 0 c 1 d (by decide) hd).mpr (by
    change (0 : Int) * Int.ofNat d < c * 1; rw [Int.zero_mul, Int.mul_one]; exact hc))
  apply mul_left_cancel' (a := mkQ c d hd) hne
  rw [mul_div_cancel' _ hne]
  exact (mkQ_mul_eq c e a d f b hd hf hb (by
    have : (c * e) * Int.ofNat b = e * (c * Int.ofNat b) := by ac_rfl
    have : a * Int.ofNat (d * f) = (a * Int.ofNat d) * Int.ofNat f := by
      change a * (Int.ofNat d * Int.ofNat f) = _; ac_rfl
    omega)).symm

/-! ### Finite Sums `finSum` and `fin2_forall` -/

def finSumAux {n : Nat} (f : Fin n → K) : (k : Nat) → k ≤ n → K
  | 0, _ => 0
  | k + 1, hk => finSumAux f k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩

def finSum {n : Nat} (f : Fin n → K) : K := finSumAux f n (Nat.le_refl n)

theorem finSumAux_add {n : Nat} (f g : Fin n → K) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux (fun j => f j + g j) k hk = finSumAux f k hk + finSumAux g k hk
  | 0, _ => (zero_add' 0).symm
  | k + 1, hk => by
    simp only [finSumAux]; rw [finSumAux_add f g k (Nat.le_of_succ_le hk)]
    rw [add_assoc', ← add_assoc' (finSumAux g k _), add_comm' (finSumAux g k _) (f ⟨k, hk⟩),
        add_assoc' (f ⟨k, hk⟩), ← add_assoc']

theorem finSum_add {n : Nat} (f g : Fin n → K) : finSum (fun j => f j + g j) = finSum f + finSum g :=
  finSumAux_add f g n (Nat.le_refl n)

theorem finSumAux_neg {n : Nat} (f : Fin n → K) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux (fun j => -f j) k hk = -(finSumAux f k hk)
  | 0, _ => neg_zero'.symm
  | k + 1, hk => by simp only [finSumAux]; rw [finSumAux_neg f k (Nat.le_of_succ_le hk), neg_add']

theorem finSum_sub {n : Nat} (f g : Fin n → K) : finSum (fun j => f j - g j) = finSum f - finSum g := by
  simp only [sub_eq_add_neg]; rw [finSum_add]; unfold finSum; rw [finSumAux_neg g n (Nat.le_refl n)]

theorem finSumAux_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux (fun j => c * f j) k hk = c * finSumAux f k hk
  | 0, _ => (mul_zero' c).symm
  | k + 1, hk => by simp only [finSumAux]; rw [finSumAux_mul_left c f k (Nat.le_of_succ_le hk), left_distrib']

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) : finSum (fun j => c * f j) = c * finSum f :=
  finSumAux_mul_left c f n (Nat.le_refl n)

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) : finSum (fun j => f j * c) = finSum f * c := by
  have h : (fun j => f j * c) = (fun j => c * f j) := funext fun j => mul_comm' (f j) c
  rw [h, finSum_mul_left, mul_comm']

theorem finSumAux_le {n : Nat} {f g : Fin n → K} (h : ∀ j, f j ≤ g j) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux f k hk ≤ finSumAux g k hk
  | 0, _ => le_refl' 0
  | k + 1, hk => add_le_add' (finSumAux_le h k (Nat.le_of_succ_le hk)) (h ⟨k, hk⟩)

theorem finSum_le {n : Nat} {f g : Fin n → K} (h : ∀ j, f j ≤ g j) : finSum f ≤ finSum g :=
  finSumAux_le h n (Nat.le_refl n)

theorem finSumAux_nonneg {n : Nat} {f : Fin n → K} (h : ∀ j, 0 ≤ f j) :
    ∀ (k : Nat) (hk : k ≤ n), 0 ≤ finSumAux f k hk
  | 0, _ => le_refl' 0
  | k + 1, hk => add_nonneg' (finSumAux_nonneg h k (Nat.le_of_succ_le hk)) (h ⟨k, hk⟩)

theorem finSum_nonneg {n : Nat} {f : Fin n → K} (h : ∀ j, 0 ≤ f j) : 0 ≤ finSum f :=
  finSumAux_nonneg h n (Nat.le_refl n)

theorem finSumAux_pos_of_pos_weights {n : Nat} {w g : Fin n → K}
    (hw : ∀ j, 0 ≤ w j) (hg : ∀ j, 0 < g j) :
    ∀ (k : Nat) (hk : k ≤ n), 0 < finSumAux w k hk → 0 < finSumAux (fun j => w j * g j) k hk
  | 0, _, hpos => False.elim (OrderedField.lt_irrefl 0 hpos)
  | k + 1, hk, hpos => by
    simp only [finSumAux] at hpos ⊢
    rcases (OrderedField.le_iff_lt_or_eq 0 (finSumAux w k (Nat.le_of_succ_le hk))).mp
        (finSumAux_nonneg hw k (Nat.le_of_succ_le hk)) with hlt | heq
    · exact add_pos_of_pos_of_nonneg'
        (finSumAux_pos_of_pos_weights hw hg k (Nat.le_of_succ_le hk) hlt)
        (mul_nonneg' (hw ⟨k, hk⟩) (le_of_lt' (hg ⟨k, hk⟩)))
    · rw [← heq, zero_add'] at hpos
      exact add_pos_of_nonneg_of_pos'
        (finSumAux_nonneg (fun j => mul_nonneg' (hw j) (le_of_lt' (hg j))) k (Nat.le_of_succ_le hk))
        (mul_pos' hpos (hg ⟨k, hk⟩))

theorem finSum_pos_of_pos_weights {n : Nat} {w g : Fin n → K}
    (hw : ∀ j, 0 ≤ w j) (hw_pos : 0 < finSum w) (hg : ∀ j, 0 < g j) :
    0 < finSum (fun j => w j * g j) :=
  finSumAux_pos_of_pos_weights hw hg n (Nat.le_refl n) hw_pos

theorem finSum_lt_of_lt_weights {n : Nat} {w f g : Fin n → K}
    (hw : ∀ j, 0 ≤ w j) (hw_pos : 0 < finSum w) (hfg : ∀ j, f j < g j) :
    finSum (fun j => w j * f j) < finSum (fun j => w j * g j) := by
  apply lt_of_sub_pos'
  rw [← finSum_sub]
  have heq : (fun j => w j * g j - w j * f j) = (fun j => w j * (g j - f j)) :=
    funext fun j => (mul_sub' (w j) (g j) (f j)).symm
  rw [heq]
  exact finSum_pos_of_pos_weights hw hw_pos (fun j => sub_pos_of_lt' (hfg j))

theorem finSum_two (f : Fin 2 → K) : finSum f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  change (0 : K) + f ⟨0, by decide⟩ + f ⟨1, by decide⟩ = _
  rw [zero_add']

theorem fin2_forall (P : Fin 2 → Prop) (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) :
    ∀ j : Fin 2, P j := by
  intro ⟨j, hj⟩; match j, hj with | 0, _ => exact h0 | 1, _ => exact h1

/-! ### Verified Structural Multivariate Polynomial Normalizer (`PExpr`, `normPoly`) -/

inductive PExpr where
  | const : Int → PExpr
  | var : Nat → PExpr
  | add : PExpr → PExpr → PExpr
  | sub : PExpr → PExpr → PExpr
  | neg : PExpr → PExpr
  | mul : PExpr → PExpr → PExpr

abbrev Monom := List Nat
abbrev Poly := List (Monom × Int)

def isZeroInt : Int → Bool | .ofNat 0 => true | _ => false
def isNonnegInt : Int → Bool | .ofNat _ => true | .negSucc _ => false

theorem isZeroInt_eq_true {c : Int} (h : isZeroInt c = true) : c = 0 := by
  cases c with
  | ofNat n => cases n with | zero => rfl | succ _ => cases h
  | negSucc _ => cases h

theorem isNonnegInt_eq_true {c : Int} (h : isNonnegInt c = true) : 0 ≤ c := by
  cases c with | ofNat n => exact Int.natCast_nonneg n | negSucc _ => cases h

def evalPExpr (env : Nat → K) : PExpr → K
  | .const c => ofIntK c
  | .var i => env i
  | .add a b => evalPExpr env a + evalPExpr env b
  | .sub a b => evalPExpr env a - evalPExpr env b
  | .neg a => -(evalPExpr env a)
  | .mul a b => evalPExpr env a * evalPExpr env b

def evalMonom (env : Nat → K) : Monom → K
  | [] => 1
  | i :: is => env i * evalMonom env is

def evalPoly (env : Nat → K) : Poly → K
  | [] => 0
  | (m, c) :: rest => ofIntK c * evalMonom env m + evalPoly env rest

def monomCmp : Monom → Monom → Ordering
  | [], [] => .eq | [], _ :: _ => .lt | _ :: _, [] => .gt
  | a :: as, b :: bs => if Nat.blt a b then .lt else if Nat.beq a b then monomCmp as bs else .gt

def insertMonom (x : Nat) : Monom → Monom
  | [] => [x] | y :: ys => if Nat.ble x y then x :: y :: ys else y :: insertMonom x ys

def mergeMonom : Monom → Monom → Monom
  | [], ys => ys | x :: xs, ys => insertMonom x (mergeMonom xs ys)

def insertTerm (m1 : Monom) (c1 : Int) : Poly → Poly
  | [] => if isZeroInt c1 then [] else [(m1, c1)]
  | (m2, c2) :: q => match monomCmp m1 m2 with
    | .lt => if isZeroInt c1 then (m2, c2) :: q else (m1, c1) :: (m2, c2) :: q
    | .gt => (m2, c2) :: insertTerm m1 c1 q
    | .eq => let s := Int.add c1 c2; if isZeroInt s then q else (m1, s) :: q

def addPoly : Poly → Poly → Poly
  | [], q => q | (m1, c1) :: p, q => insertTerm m1 c1 (addPoly p q)

def negPoly : Poly → Poly
  | [] => [] | (m, c) :: p => (m, Int.neg c) :: negPoly p

def mulTermPoly (m1 : Monom) (c1 : Int) : Poly → Poly
  | [] => [] | (m2, c2) :: q =>
    let c := Int.mul c1 c2
    if isZeroInt c then mulTermPoly m1 c1 q
    else insertTerm (mergeMonom m1 m2) c (mulTermPoly m1 c1 q)

def mulPoly : Poly → Poly → Poly
  | [], _ => [] | (m1, c1) :: p, q => addPoly (mulTermPoly m1 c1 q) (mulPoly p q)

def normPoly : PExpr → Poly
  | .const c => if isZeroInt c then [] else [([], c)]
  | .var i => [([i], 1)]
  | .add a b => addPoly (normPoly a) (normPoly b)
  | .sub a b => addPoly (normPoly a) (negPoly (normPoly b))
  | .neg a => negPoly (normPoly a)
  | .mul a b => mulPoly (normPoly a) (normPoly b)

theorem monomCmp_eq {m1 m2 : Monom} (h : monomCmp m1 m2 = .eq) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil => cases m2 with | nil => rfl | cons _ _ => simp [monomCmp] at h
  | cons a as ih =>
    cases m2 with
    | nil => simp [monomCmp] at h
    | cons b bs =>
      unfold monomCmp at h
      split at h
      · cases h
      · split at h
        · rename_i heq; rw [Nat.eq_of_beq_eq_true heq, ih h]
        · cases h

theorem evalMonom_insert (env : Nat → K) (x : Nat) (ys : Monom) :
    evalMonom env (insertMonom x ys) = env x * evalMonom env ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    unfold insertMonom; split
    · rfl
    · simp only [evalMonom]; rw [ih, ← mul_assoc', mul_comm' (env y) (env x), mul_assoc']

theorem evalMonom_merge (env : Nat → K) (m1 m2 : Monom) :
    evalMonom env (mergeMonom m1 m2) = evalMonom env m1 * evalMonom env m2 := by
  induction m1 with
  | nil => simp [mergeMonom, evalMonom, one_mul']
  | cons x xs ih => simp only [mergeMonom, evalMonom]; rw [evalMonom_insert, ih, mul_assoc']

theorem evalPoly_insertTerm (env : Nat → K) (m1 : Monom) (c1 : Int) (q : Poly) :
    evalPoly env (insertTerm m1 c1 q) = ofIntK c1 * evalMonom env m1 + evalPoly env q := by
  induction q with
  | nil =>
    unfold insertTerm; split
    · rename_i hz; rw [isZeroInt_eq_true hz]; simp [evalPoly, ofIntK, ofNatK, zero_mul', zero_add']
    · rfl
  | cons t2 q ih =>
    rcases t2 with ⟨m2, c2⟩
    unfold insertTerm
    cases hc : monomCmp m1 m2 with
    | lt =>
      dsimp only; split
      · rename_i hz; rw [isZeroInt_eq_true hz]; simp [ofIntK, ofNatK, zero_mul', zero_add']
      · rfl
    | gt =>
      dsimp only; simp only [evalPoly]; rw [ih, ← add_assoc', add_comm' (ofIntK c2 * evalMonom env m2), add_assoc']
    | eq =>
      have hm := monomCmp_eq hc; subst hm; dsimp only; split
      · rename_i hz
        have h0 : c1 + c2 = 0 := isZeroInt_eq_true hz
        simp only [evalPoly]; rw [← add_assoc', ← right_distrib', ← ofIntK_add, h0]
        change evalPoly env q = 0 * evalMonom env m1 + evalPoly env q; rw [zero_mul', zero_add']
      · simp only [evalPoly]; change ofIntK (c1 + c2) * evalMonom env m1 + evalPoly env q = _
        rw [ofIntK_add, right_distrib', add_assoc']

theorem evalPoly_add (env : Nat → K) (p q : Poly) :
    evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q := by
  induction p with
  | nil => simp [addPoly, evalPoly, zero_add']
  | cons t1 p ih => rcases t1 with ⟨m1, c1⟩; simp only [addPoly, evalPoly]; rw [evalPoly_insertTerm, ih, add_assoc']

theorem evalPoly_neg (env : Nat → K) (p : Poly) : evalPoly env (negPoly p) = -(evalPoly env p) := by
  induction p with
  | nil => simp [negPoly, evalPoly, neg_zero']
  | cons t p ih =>
    rcases t with ⟨m, c⟩; simp only [negPoly, evalPoly]
    change ofIntK (-c) * evalMonom env m + evalPoly env (negPoly p) = _
    rw [ih, ofIntK_neg, neg_mul', neg_add']

theorem evalPoly_mulTerm (env : Nat → K) (m1 : Monom) (c1 : Int) (q : Poly) :
    evalPoly env (mulTermPoly m1 c1 q) = (ofIntK c1 * evalMonom env m1) * evalPoly env q := by
  induction q with
  | nil => simp [mulTermPoly, evalPoly, mul_zero']
  | cons t2 q ih =>
    rcases t2 with ⟨m2, c2⟩; unfold mulTermPoly; dsimp only; split
    · rename_i hz
      have h0 : c1 * c2 = 0 := isZeroInt_eq_true hz
      rw [ih]; simp only [evalPoly]; rw [left_distrib']
      have ht : (ofIntK c1 * evalMonom env m1) * (ofIntK c2 * evalMonom env m2) = 0 := by
        calc (ofIntK c1 * evalMonom env m1) * (ofIntK c2 * evalMonom env m2)
            = (ofIntK c1 * ofIntK c2) * (evalMonom env m1 * evalMonom env m2) := by
              rw [mul_assoc', ← mul_assoc' (evalMonom env m1), mul_comm' (evalMonom env m1), mul_assoc' (ofIntK c2), ← mul_assoc']
          _ = ofIntK (c1 * c2) * (evalMonom env m1 * evalMonom env m2) := by rw [ofIntK_mul]
          _ = 0 := by rw [h0]; exact zero_mul' _
      rw [ht, zero_add']
    · rw [evalPoly_insertTerm, ih]; simp only [evalPoly]
      change ofIntK (c1 * c2) * evalMonom env (mergeMonom m1 m2) + _ = _
      rw [evalMonom_merge, ofIntK_mul, left_distrib']
      have ht : ofIntK c1 * ofIntK c2 * (evalMonom env m1 * evalMonom env m2) =
                ofIntK c1 * evalMonom env m1 * (ofIntK c2 * evalMonom env m2) := by
        rw [mul_assoc', ← mul_assoc' (ofIntK c2), mul_comm' (ofIntK c2), mul_assoc' (evalMonom env m1), ← mul_assoc']
      rw [ht]

theorem evalPoly_mul (env : Nat → K) (p q : Poly) :
    evalPoly env (mulPoly p q) = evalPoly env p * evalPoly env q := by
  induction p with
  | nil => simp [mulPoly, evalPoly, zero_mul']
  | cons t1 p ih => rcases t1 with ⟨m1, c1⟩; simp only [mulPoly, evalPoly]; rw [evalPoly_add, evalPoly_mulTerm, ih, right_distrib']

theorem eval_normPoly (env : Nat → K) (e : PExpr) : evalPExpr env e = evalPoly env (normPoly e) := by
  induction e with
  | const c =>
    unfold normPoly; split
    · rename_i hz; rw [isZeroInt_eq_true hz]; rfl
    · simp [evalPExpr, evalPoly, evalMonom, mul_one', add_zero']
  | var i =>
    have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
    simp only [normPoly, evalPExpr, evalPoly, evalMonom, h1, one_mul', mul_one', add_zero']
  | add a b iha ihb => simp only [evalPExpr, normPoly]; rw [evalPoly_add, iha, ihb]
  | sub a b iha ihb => simp only [evalPExpr, normPoly]; rw [evalPoly_add, evalPoly_neg, iha, ihb, sub_eq_add_neg]
  | neg a iha => simp only [evalPExpr, normPoly]; rw [evalPoly_neg, iha]
  | mul a b iha ihb => simp only [evalPExpr, normPoly]; rw [evalPoly_mul, iha, ihb]

theorem poly_eq_of_norm (env : Nat → K) (lhs rhs : PExpr) (h : normPoly (PExpr.sub lhs rhs) = []) :
    evalPExpr env lhs = evalPExpr env rhs := by
  have hev : evalPExpr env (PExpr.sub lhs rhs) = 0 := by rw [eval_normPoly, h]; rfl
  simp only [evalPExpr] at hev
  apply add_right_cancel' (c := -(evalPExpr env rhs))
  rw [← sub_eq_add_neg, hev, add_neg_cancel']

theorem evalMonom_nonneg (env : Nat → K) (henv : ∀ i, 0 ≤ env i) (m : Monom) : 0 ≤ evalMonom env m := by
  induction m with
  | nil => exact le_of_lt' zero_lt_one'
  | cons i is ih => exact mul_nonneg' (henv i) ih

theorem poly_nonneg_of_norm (env : Nat → K) (henv : ∀ i, 0 ≤ env i) (e : PExpr)
    (hall : (normPoly e).all (fun tc => isNonnegInt tc.2) = true) :
    0 ≤ evalPExpr env e := by
  rw [eval_normPoly]
  generalize normPoly e = p at hall ⊢
  induction p with
  | nil => exact le_refl' 0
  | cons t rest ih =>
    rcases t with ⟨m, c⟩
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [evalPoly]
    exact add_nonneg' (mul_nonneg' (ofIntK_nonneg (isNonnegInt_eq_true hall.1)) (evalMonom_nonneg env henv m)) (ih hall.2)

infixl:65 " +p " => PExpr.add
infixl:65 " -p " => PExpr.sub
infixl:70 " *p " => PExpr.mul
prefix:100 "-p " => PExpr.neg

/-! ### Classical Order Helpers (`sub_zero'`, `max0K`, `absK`, `ofNatK_pos`) -/

theorem sub_zero' (a : K) : a - 0 = a := by rw [sub_eq_add_neg, neg_zero', add_zero']

theorem lt_of_not_le' {a b : K} (h : ¬ a ≤ b) : b < a := by
  rcases OrderedField.lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim (h (le_of_lt' hlt))
  · exact False.elim (h (heq ▸ le_refl' a))
  · exact hgt

theorem le_of_not_lt' {a b : K} (h : ¬ a < b) : b ≤ a := by
  rcases OrderedField.lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim (h hlt)
  · exact heq ▸ le_refl' a
  · exact le_of_lt' hgt

theorem not_le_of_gt' {a b : K} (h : b < a) : ¬ a ≤ b := fun hle =>
  OrderedField.lt_irrefl a (lt_of_le_of_lt' hle h)

theorem ofNatK_pos {n : Nat} (hn : 0 < n) : (0 : K) < ofNatK n := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k => exact add_pos_of_nonneg_of_pos' (ofNatK_nonneg k) zero_lt_one'

theorem ofNatK_add (m n : Nat) : (ofNatK (m + n) : K) = ofNatK m + ofNatK n := by
  induction n with
  | zero => change ofNatK m = ofNatK m + 0; rw [add_zero']
  | succ k ih =>
    change ofNatK (m + k) + 1 = ofNatK m + (ofNatK k + 1)
    rw [ih, add_assoc']

noncomputable def max0K (x : K) : K :=
  @ite K (0 ≤ x) (Classical.propDecidable _) x 0

noncomputable def absK (x : K) : K :=
  @ite K (0 ≤ x) (Classical.propDecidable _) x (-x)

theorem max0K_of_nonneg {x : K} (hx : 0 ≤ x) : max0K x = x := by
  unfold max0K; exact ite_eq_left hx

theorem max0K_of_le_zero {x : K} (hx : x ≤ 0) : max0K x = 0 := by
  unfold max0K
  by_cases h : 0 ≤ x
  · rw [ite_eq_left h]
    rcases (OrderedField.le_iff_lt_or_eq 0 x).mp h with hlt | heq
    · exact False.elim (not_le_of_gt' hlt hx)
    · exact heq.symm
  · exact ite_eq_right h

theorem absK_of_nonneg {x : K} (hx : 0 ≤ x) : absK x = x := by
  unfold absK; exact ite_eq_left hx

theorem absK_of_le_zero {x : K} (hx : x ≤ 0) : absK x = -x := by
  unfold absK
  by_cases h : 0 ≤ x
  · rw [ite_eq_left h]
    rcases (OrderedField.le_iff_lt_or_eq 0 x).mp h with hlt | heq
    · exact False.elim (not_le_of_gt' hlt hx)
    · rw [← heq, neg_zero']
  · exact ite_eq_right h

theorem absK_le_iff {x b : K} : absK x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  constructor
  · intro h
    by_cases hx : 0 ≤ x
    · rw [absK_of_nonneg hx] at h
      refine ⟨?_, h⟩
      have hb : 0 ≤ b := le_trans' hx h
      have hnb : -b ≤ 0 := by
        have h1 : -b + 0 ≤ -b + b := add_le_add_left' (-b) hb
        rw [add_zero', neg_add_cancel'] at h1; exact h1
      exact le_trans' hnb hx
    · have hlt := lt_of_not_le' hx
      rw [absK_of_le_zero (le_of_lt' hlt)] at h
      refine ⟨?_, le_trans' (le_of_lt' hlt) (le_trans' (le_of_lt' (neg_pos_of_neg' hlt)) h)⟩
      have hstep := add_le_add_left' (-b) (add_le_add_right' x h)
      have hL2 : -b + (-x + x) = -b := by rw [neg_add_cancel', add_zero']
      have hR2 : -b + (b + x) = x := by rw [← add_assoc', neg_add_cancel', zero_add']
      rw [hL2, hR2] at hstep; exact hstep
  · intro ⟨hlo, hhi⟩
    by_cases hx : 0 ≤ x
    · rw [absK_of_nonneg hx]; exact hhi
    · rw [absK_of_le_zero (le_of_lt' (lt_of_not_le' hx))]
      have h1 := add_le_add_right' (-x) (add_le_add_left' b hlo)
      have hL : b + -b + -x = -x := by rw [add_neg_cancel', zero_add']
      have hR : b + x + -x = b := by rw [add_assoc', add_neg_cancel', add_zero']
      rw [hL, hR] at h1; exact h1
/-! ## Section 2: Fraction & Order Auxiliary Lemmas -/

theorem div_one' (a : K) : a / 1 = a := by
  have hinv1 : OrderedField.inv (1 : K) = 1 := by
    have h : (1 : K) * OrderedField.inv 1 = 1 :=
      OrderedField.mul_inv_cancel (1 : K) (ne_of_gt' zero_lt_one')
    rw [one_mul'] at h; exact h
  change a * OrderedField.inv 1 = a
  rw [hinv1, mul_one']

theorem div_lt_iff_of_pos' {a b c : K} (hb : 0 < b) : a / b < c ↔ a < c * b := by
  have h := div_lt_div_iff' (a := a) (b := b) (c := c) (d := 1) hb zero_lt_one'
  rw [div_one', mul_one'] at h; exact h

theorem lt_div_iff_of_pos' {a b c : K} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  have h := div_lt_div_iff' (a := a) (b := 1) (c := b) (d := c) zero_lt_one' hc
  rw [div_one', mul_one'] at h; exact h

theorem le_div_iff_of_pos' {a b c : K} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have h := div_le_div_iff' (a := a) (b := 1) (c := b) (d := c) zero_lt_one' hc
  rw [div_one', mul_one'] at h; exact h

theorem div_eq_div_iff' {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => x * (b * d)) h
    have hL : (a / b) * (b * d) = a * d := by rw [← mul_assoc', div_mul_cancel' a hb]
    have hR : (c / d) * (b * d) = c * b := by rw [mul_comm' b d, ← mul_assoc', div_mul_cancel' c hd]
    rw [hL, hR] at h1; exact h1
  · intro h
    have hbd : b * d ≠ 0 := fun h0 => by
      have h2 : d = 0 := by
        have h3 := congrArg (fun x => OrderedField.inv b * x) h0
        rw [← mul_assoc', inv_mul_cancel' hb, one_mul', mul_zero'] at h3; exact h3
      exact hd h2
    apply mul_left_cancel' (a := b * d) hbd
    have hL : (b * d) * (a / b) = a * d := by rw [mul_comm' (b * d) (a / b), ← mul_assoc', div_mul_cancel' a hb]
    have hR : (b * d) * (c / d) = c * b := by rw [mul_comm' (b * d) (c / d), mul_comm' b d, ← mul_assoc', div_mul_cancel' c hd]
    rw [hL, hR]; exact h

theorem div_eq_iff_of_ne_zero' {a b c : K} (hb : b ≠ 0) : a / b = c ↔ a = c * b := by
  have h := div_eq_div_iff' (a := a) (b := b) (c := c) (d := 1) hb (ne_of_gt' zero_lt_one')
  rw [div_one', mul_one'] at h; exact h

theorem div_sub_div' {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b - c / d = (a * d - c * b) / (b * d) := by
  have hbd : b * d ≠ 0 := fun h0 => by
    have h3 := congrArg (fun x => OrderedField.inv b * x) h0
    rw [← mul_assoc', inv_mul_cancel' hb, one_mul', mul_zero'] at h3
    exact hd h3
  apply mul_left_cancel' (a := b * d) hbd
  rw [mul_sub', mul_div_cancel' (a * d - c * b) hbd]
  have hL : (b * d) * (a / b) = a * d := by rw [mul_comm' (b * d) (a / b), ← mul_assoc', div_mul_cancel' a hb]
  have hR : (b * d) * (c / d) = c * b := by rw [mul_comm' (b * d) (c / d), mul_comm' b d, ← mul_assoc', div_mul_cancel' c hd]
  rw [hL, hR]

theorem mul_eq_zero_iff' {a b : K} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have h1 := congrArg (fun x => OrderedField.inv a * x) h
      rw [← mul_assoc', inv_mul_cancel' ha, one_mul', mul_zero'] at h1; exact h1
  · intro h
    rcases h with rfl | rfl
    · exact zero_mul' b
    · exact mul_zero' a

theorem lt_of_sq_lt_sq' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a < b * b) : a < b := by
  by_cases hle : b ≤ a
  · have h1 := mul_le_mul_of_nonneg_left' hb hle
    have h2 := mul_le_mul_of_nonneg_right' ha hle
    exact False.elim (not_le_of_gt' h (le_trans' h1 h2))
  · exact lt_of_not_le' hle

theorem ofIntK_two : (ofIntK 2 : K) = 1 + 1 := by
  change (0 : K) + 1 + 1 = 1 + 1; rw [zero_add']

theorem ofIntK_four : (ofIntK 4 : K) = (1 + 1) + (1 + 1) := by
  change (0 : K) + 1 + 1 + 1 + 1 = (1 + 1) + (1 + 1)
  rw [zero_add', add_assoc']


theorem div_le_iff_of_pos' {a b c : K} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  have h := div_le_div_iff' (a := a) (b := b) (c := c) (d := 1) hb zero_lt_one'
  rw [div_one', mul_one'] at h; exact h

theorem mul_add' (a b c : K) : a * (b + c) = a * b + a * c := OrderedField.left_distrib a b c

theorem add_lt_add_left' (c : K) {a b : K} (h : a < b) : c + a < c + b :=
  OrderedField.add_lt_add_left a b c h

theorem neg_lt_zero_of_pos' {a : K} (h : 0 < a) : -a < 0 := by
  have h1 := add_lt_add_left' (-a) h
  rw [add_zero', neg_add_cancel'] at h1; exact h1

theorem neg_nonpos_of_nonneg' {a : K} (h : 0 ≤ a) : -a ≤ 0 := by
  rcases (OrderedField.le_iff_lt_or_eq 0 a).mp h with hlt | heq
  · exact le_of_lt' (neg_lt_zero_of_pos' hlt)
  · rw [← heq, neg_zero']; exact le_refl' 0

theorem sub_nonpos_of_le' {a b : K} (h : a ≤ b) : a - b ≤ 0 := by
  have h1 := sub_nonneg_of_le' h
  have h2 := neg_nonpos_of_nonneg' h1
  have heq : a - b = -(b - a) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add', neg_neg', add_comm']
  rw [heq]; exact h2

theorem le_antisymm' {a b : K} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h1 with hlt | heq
  · exact False.elim (not_le_of_gt' hlt h2)
  · exact heq

theorem zero_sub' (a : K) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add']

theorem add_sub_cancel_left' (a b : K) : a + (b - a) = b := by
  rw [sub_eq_add_neg, add_comm' b (-a), ← add_assoc', add_neg_cancel', zero_add']


/-! ## Section 3: Custom Mathematical Epidemiology Definitions -/

/-- Convalescent immunity fraction `κ = γ / (μ + ω + γ)` at the single-strain SIRS equilibrium. -/
def convalescentFrac (mu omega gamma : K) : K :=
  gamma / (mu + omega + gamma)

/-- Resident-strain equilibrium susceptible fraction `S_1^* = 1 / R_1`. -/
def residentSusceptible (R : K) : K :=
  1 / R

/-- Resident-strain equilibrium infected fraction `I_1^* = ((μ + ω)/(μ + ω + γ)) · (1 - 1/R_1)`. -/
def residentInfected (mu omega gamma R : K) : K :=
  ((mu + omega) / (mu + omega + gamma)) * (1 - 1 / R)

/-- Resident-strain equilibrium recovered fraction `R_1^* = κ · (1 - 1/R_1)`. -/
def residentRecovered (mu omega gamma R : K) : K :=
  convalescentFrac mu omega gamma * (1 - 1 / R)

/-- Exact invasion reproduction number `R_{2|1}` of variant 2 with immune escape `σ_{12} ∈ [0, 1]`
    invading resident strain 1 at equilibrium `(S_1^*, I_1^*, R_1^*)`. -/
def invasionR (mu omega gamma1 R1 R2 sigma12 : K) : K :=
  R2 * (1 / R1 + sigma12 * convalescentFrac mu omega gamma1 * (1 - 1 / R1))

/-- Exact critical immune-escape threshold `σ_{12}^crit = (R_1 - R_2) / (κ_1 R_2 (R_1 - 1))`
    above which a less-transmissible variant (`1 < R_2 < R_1`) invades resident strain 1. -/
def criticalEscape (mu omega gamma1 R1 R2 : K) : K :=
  (R1 - R2) / (convalescentFrac mu omega gamma1 * R2 * (R1 - 1))

/-- Effective recovery rate under Holling Type II hospital capacity saturation:
    `g(I) = γ_0 + γ_h / (1 + b I)`. -/
def effRecovery (g0 gh b I : K) : K :=
  g0 + gh / (1 + b * I)

/-- Basic reproduction number at the DFE under full hospital capacity: `R_0^hosp = β / (μ + γ_0 + γ_h)`. -/
def hospitalR0 (beta mu g0 gh : K) : K :=
  beta / (mu + g0 + gh)

/-- Exact endemic equilibrium polynomial `P_hosp(I)` of the hospital-capacity-saturation SIRS system. -/
def hospitalPoly (mu omega g0 gh b beta I : K) : K :=
  (mu + omega) * ((mu + g0) * (1 + b * I) + gh) +
  beta * I * ((mu + omega + g0) * (1 + b * I) + gh) -
  beta * (mu + omega) * (1 + b * I)

/-- Leading quadratic coefficient `a_2 = β b (μ + ω + γ_0)` of `hospitalPoly`. -/
def hospA2 (mu omega g0 b beta : K) : K :=
  beta * b * (mu + omega + g0)

/-- Linear coefficient `a_1 = (μ + ω) b (μ + γ_0 - β) + β (μ + ω + γ_0 + γ_h)` of `hospitalPoly`. -/
def hospA1 (mu omega g0 gh b beta : K) : K :=
  (mu + omega) * b * (mu + g0 - beta) + beta * (mu + omega + g0 + gh)

/-- Constant coefficient `a_0 = (μ + ω)(μ + γ_0 + γ_h - β)` of `hospitalPoly`. -/
def hospA0 (mu omega g0 gh beta : K) : K :=
  (mu + omega) * (mu + g0 + gh - beta)

/-- Exact critical hospital saturation parameter `b_crit = (μ+γ_0+γ_h)(μ+ω+γ_0+γ_h) / ((μ+ω) γ_h)`
    separating forward transcritical transition (`b ≤ b_crit`) from backward bifurcation (`b > b_crit`). -/
def criticalHospitalSaturation (mu omega g0 gh : K) : K :=
  (mu + g0 + gh) * (mu + omega + g0 + gh) / ((mu + omega) * gh)

/-- `(1,1)` entry of the planar `(I, R)` Jacobian at an endemic equilibrium `I`:
    `J_{11} = I (b γ_h / (1 + b I)^2 - β)`. -/
def hospJac11 (gh b beta I : K) : K :=
  I * (b * gh / ((1 + b * I) * (1 + b * I)) - beta)

/-- `(1,2)` entry of the planar `(I, R)` Jacobian: `J_{12} = -β I`. -/
def hospJac12 (beta I : K) : K :=
  -(beta * I)

/-- `(2,1)` entry of the planar `(I, R)` Jacobian: `J_{21} = γ_0 + γ_h / (1 + b I)^2`. -/
def hospJac21 (g0 gh b I : K) : K :=
  g0 + gh / ((1 + b * I) * (1 + b * I))

/-- `(2,2)` entry of the planar `(I, R)` Jacobian: `J_{22} = -(μ + ω)`. -/
def hospJac22 (mu omega : K) : K :=
  -(mu + omega)

/-- Trace of the planar `(I, R)` Jacobian at an endemic equilibrium `I` (controls Hopf instability). -/
def hospJacTrace (mu omega gh b beta I : K) : K :=
  hospJac11 gh b beta I + hospJac22 mu omega

/-- Determinant of the planar `(I, R)` Jacobian at an endemic equilibrium `I` (controls saddle instability). -/
def hospJacDet (mu omega g0 gh b beta I : K) : K :=
  hospJac11 gh b beta I * hospJac22 mu omega - hospJac12 beta I * hospJac21 g0 gh b I

/-! ## Section 4: Part A — Two-Strain Competitive Exclusion & Immune-Escape Invasion Thresholds -/

/-- Theorem A1: Simplex conservation and strict positivity of the single-strain SIRS equilibrium. -/
theorem resident_equilibrium_simplex_conservation (mu omega gamma R : K)
    (hmu : 0 < mu) (homega : 0 ≤ omega) (hgamma : 0 < gamma) (hR : 1 < R) :
    residentSusceptible R + residentInfected mu omega gamma R + residentRecovered mu omega gamma R = 1 ∧
    0 < residentSusceptible R ∧
    0 < residentInfected mu omega gamma R ∧
    0 < residentRecovered mu omega gamma R := by
  have hmo : 0 < mu + omega := add_pos_of_pos_of_nonneg' hmu homega
  have hden : 0 < mu + omega + gamma := add_pos' hmo hgamma
  have hRpos : 0 < R := OrderedField.lt_trans 0 1 R zero_lt_one' hR
  have h1R_lt : 1 / R < 1 := by
    rw [div_lt_iff_of_pos' hRpos, one_mul']; exact hR
  have h1m : 0 < 1 - 1 / R := sub_pos_of_lt' h1R_lt
  have hsum_k : (mu + omega) / (mu + omega + gamma) + convalescentFrac mu omega gamma = 1 := by
    unfold convalescentFrac
    apply mul_left_cancel' (a := mu + omega + gamma) (ne_of_gt' hden)
    rw [mul_add', mul_one', mul_div_cancel' _ (ne_of_gt' hden), mul_div_cancel' _ (ne_of_gt' hden)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold residentSusceptible residentInfected residentRecovered
    rw [add_assoc', ← right_distrib', hsum_k, one_mul', add_sub_cancel_left']
  · unfold residentSusceptible; exact div_pos' zero_lt_one' hRpos
  · unfold residentInfected; exact mul_pos' (div_pos' hmo hden) h1m
  · unfold residentRecovered convalescentFrac; exact mul_pos' (div_pos' hgamma hden) h1m

/-- Theorem A2 (Bremermann–Thieme Competitive Exclusion under Complete Cross-Immunity):
    when `σ_{12} = 0`, `R_{2|1} = R_2 / R_1`, `1 < R_{2|1} ↔ R_1 < R_2`, and mutual invasion is impossible. -/
theorem complete_cross_immunity_exclusion (mu omega gamma1 gamma2 R1 R2 : K)
    (hR1 : 0 < R1) (hR2 : 0 < R2) :
    invasionR mu omega gamma1 R1 R2 0 = R2 / R1 ∧
    (1 < invasionR mu omega gamma1 R1 R2 0 ↔ R1 < R2) ∧
    ¬(1 < invasionR mu omega gamma1 R1 R2 0 ∧ 1 < invasionR mu omega gamma2 R2 R1 0) := by
  have heq : ∀ g a b : K, invasionR mu omega g a b 0 = b / a := fun g a b => by
    unfold invasionR
    rw [zero_mul', zero_mul', add_zero']
    change b * (1 * OrderedField.inv a) = b * OrderedField.inv a
    rw [one_mul']
  have hiff : ∀ g a b : K, 0 < a → (1 < invasionR mu omega g a b 0 ↔ a < b) := fun g a b ha => by
    rw [heq, lt_div_iff_of_pos' ha, one_mul']
  refine ⟨heq gamma1 R1 R2, hiff gamma1 R1 R2 hR1, ?_⟩
  intro ⟨h12, h21⟩
  have hlt1 := (hiff gamma1 R1 R2 hR1).mp h12
  have hlt2 := (hiff gamma2 R2 R1 hR2).mp h21
  exact OrderedField.lt_irrefl R1 (OrderedField.lt_trans R1 R2 R1 hlt1 hlt2)

/-- Helper: exact factored form `R_{2|1} = (R_2 / R_1) · (1 + σ_{12} κ_1 (R_1 - 1))`. -/
theorem invasionR_factored (mu omega gamma1 R1 R2 sigma12 : K) (hR1 : R1 ≠ 0) :
    invasionR mu omega gamma1 R1 R2 sigma12 =
      (R2 / R1) * (1 + sigma12 * convalescentFrac mu omega gamma1 * (R1 - 1)) := by
  unfold invasionR
  apply mul_left_cancel' (a := R1) hR1
  have hL : R1 * (R2 * (1 / R1 + sigma12 * convalescentFrac mu omega gamma1 * (1 - 1 / R1))) =
      R2 * (1 + sigma12 * convalescentFrac mu omega gamma1 * (R1 - 1)) := by
    have h1 : R1 * (1 / R1) = 1 := mul_div_cancel' 1 hR1
    have h2 : R1 * (1 - 1 / R1) = R1 - 1 := by
      rw [mul_sub', mul_one', h1]
    calc R1 * (R2 * (1 / R1 + sigma12 * convalescentFrac mu omega gamma1 * (1 - 1 / R1)))
        = R2 * (R1 * (1 / R1) + sigma12 * convalescentFrac mu omega gamma1 * (R1 * (1 - 1 / R1))) := by
          let ev : Nat → K := fun
            | 0 => R1 | 1 => R2 | 2 => 1 / R1
            | 3 => sigma12 * convalescentFrac mu omega gamma1 | 4 => 1 - 1 / R1 | _ => 0
          exact poly_eq_of_norm ev
            (PExpr.var 0 *p (PExpr.var 1 *p (PExpr.var 2 +p PExpr.var 3 *p PExpr.var 4)))
            (PExpr.var 1 *p (PExpr.var 0 *p PExpr.var 2 +p PExpr.var 3 *p (PExpr.var 0 *p PExpr.var 4))) rfl
      _ = R2 * (1 + sigma12 * convalescentFrac mu omega gamma1 * (R1 - 1)) := by rw [h1, h2]
  have hR : R1 * ((R2 / R1) * (1 + sigma12 * convalescentFrac mu omega gamma1 * (R1 - 1))) =
      R2 * (1 + sigma12 * convalescentFrac mu omega gamma1 * (R1 - 1)) := by
    rw [← mul_assoc', mul_div_cancel' R2 hR1]
  rw [hL, hR]

/-- Theorem A3: Exact immune-escape invasion threshold for a less-transmissible variant (`1 < R_2 < R_1`):
    `R_{2|1} > 1 ↔ σ_{12} > σ_{12}^crit`. -/
theorem immune_escape_invasion_threshold_iff (mu omega gamma1 R1 R2 sigma12 : K)
    (hmu : 0 < mu) (homega : 0 ≤ omega) (hgamma1 : 0 < gamma1)
    (hR2_gt1 : 1 < R2) (hR2_lt_R1 : R2 < R1) :
    1 < invasionR mu omega gamma1 R1 R2 sigma12 ↔
      criticalEscape mu omega gamma1 R1 R2 < sigma12 := by
  have hR1_gt1 : 1 < R1 := OrderedField.lt_trans 1 R2 R1 hR2_gt1 hR2_lt_R1
  have hR1_pos : 0 < R1 := OrderedField.lt_trans 0 1 R1 zero_lt_one' hR1_gt1
  have hR2_pos : 0 < R2 := OrderedField.lt_trans 0 1 R2 zero_lt_one' hR2_gt1
  have hmo : 0 < mu + omega := add_pos_of_pos_of_nonneg' hmu homega
  have hk1 : 0 < convalescentFrac mu omega gamma1 := div_pos' hgamma1 (add_pos' hmo hgamma1)
  have hden : 0 < convalescentFrac mu omega gamma1 * R2 * (R1 - 1) :=
    mul_pos' (mul_pos' hk1 hR2_pos) (sub_pos_of_lt' hR1_gt1)
  rw [invasionR_factored mu omega gamma1 R1 R2 sigma12 (ne_of_gt' hR1_pos)]
  unfold criticalEscape
  rw [div_lt_iff_of_pos' hden]
  have hmul_div : (R2 / R1) * (1 + sigma12 * convalescentFrac mu omega gamma1 * (R1 - 1)) =
      (R2 * (1 + sigma12 * convalescentFrac mu omega gamma1 * (R1 - 1))) / R1 := by
    change (R2 * OrderedField.inv R1) * _ = (R2 * _) * OrderedField.inv R1
    rw [mul_assoc', mul_comm' (OrderedField.inv R1), ← mul_assoc']
  rw [hmul_div, lt_div_iff_of_pos' hR1_pos, one_mul']
  have hgap :
      R2 * (1 + sigma12 * convalescentFrac mu omega gamma1 * (R1 - 1)) - R1 =
      sigma12 * (convalescentFrac mu omega gamma1 * R2 * (R1 - 1)) - (R1 - R2) := by
    have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
    let ev : Nat → K := fun
      | 0 => R1 | 1 => R2 | 2 => sigma12 | 3 => convalescentFrac mu omega gamma1 | _ => 0
    have h := poly_eq_of_norm ev
      (PExpr.var 1 *p (PExpr.const 1 +p PExpr.var 2 *p PExpr.var 3 *p (PExpr.var 0 -p PExpr.const 1)) -p PExpr.var 0)
      (PExpr.var 2 *p (PExpr.var 3 *p PExpr.var 1 *p (PExpr.var 0 -p PExpr.const 1)) -p (PExpr.var 0 -p PExpr.var 1)) rfl
    simpa [evalPExpr, ev, h1'] using h
  constructor
  · intro h; have hp := sub_pos_of_lt' h; rw [hgap] at hp; exact lt_of_sub_pos' hp
  · intro h; have hp := sub_pos_of_lt' h; rw [← hgap] at hp; exact lt_of_sub_pos' hp

/-- Theorem A4 (Coinfection-Exclusion Floor at 100% Immune Escape):
    even full immune escape (`σ_{12} = 1`) permits invasion of a less-transmissible variant iff
    `R_2 > R_1 / (1 + κ_1 (R_1 - 1))`. -/
theorem full_immune_escape_feasibility_iff (mu omega gamma1 R1 R2 : K)
    (hmu : 0 < mu) (homega : 0 ≤ omega) (hgamma1 : 0 < gamma1)
    (hR2_gt1 : 1 < R2) (hR2_lt_R1 : R2 < R1) :
    criticalEscape mu omega gamma1 R1 R2 < 1 ↔
      R1 / (1 + convalescentFrac mu omega gamma1 * (R1 - 1)) < R2 := by
  have hR1_gt1 : 1 < R1 := OrderedField.lt_trans 1 R2 R1 hR2_gt1 hR2_lt_R1
  have hR2_pos : 0 < R2 := OrderedField.lt_trans 0 1 R2 zero_lt_one' hR2_gt1
  have hmo : 0 < mu + omega := add_pos_of_pos_of_nonneg' hmu homega
  have hk1 : 0 < convalescentFrac mu omega gamma1 := div_pos' hgamma1 (add_pos' hmo hgamma1)
  have hden1 : 0 < convalescentFrac mu omega gamma1 * R2 * (R1 - 1) :=
    mul_pos' (mul_pos' hk1 hR2_pos) (sub_pos_of_lt' hR1_gt1)
  have hden2 : 0 < 1 + convalescentFrac mu omega gamma1 * (R1 - 1) :=
    add_pos' zero_lt_one' (mul_pos' hk1 (sub_pos_of_lt' hR1_gt1))
  unfold criticalEscape
  rw [div_lt_iff_of_pos' hden1, one_mul', div_lt_iff_of_pos' hden2]
  have hgap :
      convalescentFrac mu omega gamma1 * R2 * (R1 - 1) - (R1 - R2) =
      R2 * (1 + convalescentFrac mu omega gamma1 * (R1 - 1)) - R1 := by
    have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
    let ev : Nat → K := fun | 0 => R1 | 1 => R2 | 2 => convalescentFrac mu omega gamma1 | _ => 0
    have h := poly_eq_of_norm ev
      (PExpr.var 2 *p PExpr.var 1 *p (PExpr.var 0 -p PExpr.const 1) -p (PExpr.var 0 -p PExpr.var 1))
      (PExpr.var 1 *p (PExpr.const 1 +p PExpr.var 2 *p (PExpr.var 0 -p PExpr.const 1)) -p PExpr.var 0) rfl
    simpa [evalPExpr, ev, h1'] using h
  constructor
  · intro h; have hp := sub_pos_of_lt' h; rw [hgap] at hp; exact lt_of_sub_pos' hp
  · intro h; have hp := sub_pos_of_lt' h; rw [← hgap] at hp; exact lt_of_sub_pos' hp

/-- Theorem A5: A less-transmissible immune-escape variant (`1 < R_2 < R_1`) that invades
    (`σ_{12} > σ_{12}^crit`) ALWAYS enters protected coexistence (`R_{2|1} > 1 ∧ R_{1|2} > 1`)
    and can NEVER competitively exclude the resident strain via pairwise invasion. -/
theorem less_transmissible_variant_coexists_never_replaces
    (mu omega gamma1 gamma2 R1 R2 sigma12 sigma21 : K)
    (hmu : 0 < mu) (homega : 0 ≤ omega) (hgamma1 : 0 < gamma1) (hgamma2 : 0 < gamma2)
    (hR2_gt1 : 1 < R2) (hR2_lt_R1 : R2 < R1) (hs21 : 0 ≤ sigma21)
    (hesc : criticalEscape mu omega gamma1 R1 R2 < sigma12) :
    1 < invasionR mu omega gamma1 R1 R2 sigma12 ∧
    1 < invasionR mu omega gamma2 R2 R1 sigma21 := by
  have hR2_pos : 0 < R2 := OrderedField.lt_trans 0 1 R2 zero_lt_one' hR2_gt1
  have hR1_pos : 0 < R1 := OrderedField.lt_trans 0 R2 R1 hR2_pos hR2_lt_R1
  have hmo : 0 < mu + omega := add_pos_of_pos_of_nonneg' hmu homega
  have hk2 : 0 < convalescentFrac mu omega gamma2 := div_pos' hgamma2 (add_pos' hmo hgamma2)
  have h21 := (immune_escape_invasion_threshold_iff mu omega gamma1 R1 R2 sigma12 hmu homega hgamma1 hR2_gt1 hR2_lt_R1).mpr hesc
  refine ⟨h21, ?_⟩
  rw [invasionR_factored mu omega gamma2 R2 R1 sigma21 (ne_of_gt' hR2_pos)]
  have hfac_ge1 : 1 ≤ 1 + sigma21 * convalescentFrac mu omega gamma2 * (R2 - 1) := by
    have hnn : 0 ≤ sigma21 * convalescentFrac mu omega gamma2 * (R2 - 1) :=
      mul_nonneg' (mul_nonneg' hs21 (le_of_lt' hk2)) (le_of_lt' (sub_pos_of_lt' hR2_gt1))
    have h := add_le_add_left' 1 hnn
    rw [add_zero'] at h; exact h
  have hratio_gt1 : 1 < R1 / R2 := by
    rw [lt_div_iff_of_pos' hR2_pos, one_mul']; exact hR2_lt_R1
  have hmul := mul_le_mul_of_nonneg_left' (le_of_lt' (div_pos' hR1_pos hR2_pos)) hfac_ge1
  rw [mul_one'] at hmul
  exact lt_of_lt_of_le' hratio_gt1 hmul

/-- Theorem A6 (Exact Mutual-Invasion Product Identity & Impossibility of Founder-Effect Exclusion):
    `R_{2|1} · R_{1|2} = (1 + σ_{12} κ_1 (R_1 - 1))(1 + σ_{21} κ_2 (R_2 - 1)) ≥ 1`,
    so `R_{2|1} < 1 ∧ R_{1|2} < 1` is algebraically impossible. -/
theorem mutual_invasion_product_identity_and_no_exclusion
    (mu omega gamma1 gamma2 R1 R2 sigma12 sigma21 : K)
    (hmu : 0 < mu) (homega : 0 ≤ omega) (hgamma1 : 0 < gamma1) (hgamma2 : 0 < gamma2)
    (hR1 : 1 < R1) (hR2 : 1 < R2) (hs12 : 0 ≤ sigma12) (hs21 : 0 ≤ sigma21) :
    invasionR mu omega gamma1 R1 R2 sigma12 * invasionR mu omega gamma2 R2 R1 sigma21 =
      (1 + sigma12 * convalescentFrac mu omega gamma1 * (R1 - 1)) *
      (1 + sigma21 * convalescentFrac mu omega gamma2 * (R2 - 1)) ∧
    1 ≤ invasionR mu omega gamma1 R1 R2 sigma12 * invasionR mu omega gamma2 R2 R1 sigma21 ∧
    ¬(invasionR mu omega gamma1 R1 R2 sigma12 < 1 ∧ invasionR mu omega gamma2 R2 R1 sigma21 < 1) := by
  have hR1_pos : 0 < R1 := OrderedField.lt_trans 0 1 R1 zero_lt_one' hR1
  have hR2_pos : 0 < R2 := OrderedField.lt_trans 0 1 R2 zero_lt_one' hR2
  have hmo : 0 < mu + omega := add_pos_of_pos_of_nonneg' hmu homega
  have hk1 : 0 < convalescentFrac mu omega gamma1 := div_pos' hgamma1 (add_pos' hmo hgamma1)
  have hk2 : 0 < convalescentFrac mu omega gamma2 := div_pos' hgamma2 (add_pos' hmo hgamma2)
  have hprod : invasionR mu omega gamma1 R1 R2 sigma12 * invasionR mu omega gamma2 R2 R1 sigma21 =
      (1 + sigma12 * convalescentFrac mu omega gamma1 * (R1 - 1)) *
      (1 + sigma21 * convalescentFrac mu omega gamma2 * (R2 - 1)) := by
    rw [invasionR_factored mu omega gamma1 R1 R2 sigma12 (ne_of_gt' hR1_pos),
        invasionR_factored mu omega gamma2 R2 R1 sigma21 (ne_of_gt' hR2_pos)]
    have hcancel : (R2 / R1) * (R1 / R2) = 1 := by
      apply mul_left_cancel' (a := R1 * R2) (ne_of_gt' (mul_pos' hR1_pos hR2_pos))
      rw [mul_one']
      calc (R1 * R2) * ((R2 / R1) * (R1 / R2))
          = (R1 * (R2 / R1)) * (R2 * (R1 / R2)) := by
            let ev : Nat → K := fun | 0 => R1 | 1 => R2 | 2 => R2 / R1 | 3 => R1 / R2 | _ => 0
            exact poly_eq_of_norm ev
              ((PExpr.var 0 *p PExpr.var 1) *p (PExpr.var 2 *p PExpr.var 3))
              ((PExpr.var 0 *p PExpr.var 2) *p (PExpr.var 1 *p PExpr.var 3)) rfl
        _ = R2 * R1 := by rw [mul_div_cancel' R2 (ne_of_gt' hR1_pos), mul_div_cancel' R1 (ne_of_gt' hR2_pos)]
        _ = R1 * R2 := mul_comm' R2 R1
    calc ((R2 / R1) * (1 + sigma12 * convalescentFrac mu omega gamma1 * (R1 - 1))) *
          ((R1 / R2) * (1 + sigma21 * convalescentFrac mu omega gamma2 * (R2 - 1)))
        = ((R2 / R1) * (R1 / R2)) *
          ((1 + sigma12 * convalescentFrac mu omega gamma1 * (R1 - 1)) *
           (1 + sigma21 * convalescentFrac mu omega gamma2 * (R2 - 1))) := by
          let ev : Nat → K := fun
            | 0 => R2 / R1 | 1 => R1 / R2
            | 2 => 1 + sigma12 * convalescentFrac mu omega gamma1 * (R1 - 1)
            | 3 => 1 + sigma21 * convalescentFrac mu omega gamma2 * (R2 - 1) | _ => 0
          exact poly_eq_of_norm ev
            ((PExpr.var 0 *p PExpr.var 2) *p (PExpr.var 1 *p PExpr.var 3))
            ((PExpr.var 0 *p PExpr.var 1) *p (PExpr.var 2 *p PExpr.var 3)) rfl
      _ = _ := by rw [hcancel, one_mul']
  have hf1_ge1 : 1 ≤ 1 + sigma12 * convalescentFrac mu omega gamma1 * (R1 - 1) := by
    have h := add_le_add_left' 1 (mul_nonneg' (mul_nonneg' hs12 (le_of_lt' hk1)) (le_of_lt' (sub_pos_of_lt' hR1)))
    rw [add_zero'] at h; exact h
  have hf2_ge1 : 1 ≤ 1 + sigma21 * convalescentFrac mu omega gamma2 * (R2 - 1) := by
    have h := add_le_add_left' 1 (mul_nonneg' (mul_nonneg' hs21 (le_of_lt' hk2)) (le_of_lt' (sub_pos_of_lt' hR2)))
    rw [add_zero'] at h; exact h
  have hge1 : 1 ≤ invasionR mu omega gamma1 R1 R2 sigma12 * invasionR mu omega gamma2 R2 R1 sigma21 := by
    rw [hprod]
    have h1 := mul_le_mul_of_nonneg_left' (le_trans' (le_of_lt' zero_lt_one') hf1_ge1) hf2_ge1
    rw [mul_one'] at h1
    exact le_trans' hf1_ge1 h1
  refine ⟨hprod, hge1, ?_⟩
  intro ⟨h21_lt, h12_lt⟩
  have h21_pos : 0 < invasionR mu omega gamma1 R1 R2 sigma12 := by
    rw [invasionR_factored mu omega gamma1 R1 R2 sigma12 (ne_of_gt' hR1_pos)]
    exact mul_pos' (div_pos' hR2_pos hR1_pos) (lt_of_lt_of_le' zero_lt_one' hf1_ge1)
  have hmul_lt : invasionR mu omega gamma1 R1 R2 sigma12 * invasionR mu omega gamma2 R2 R1 sigma21 < 1 := by
    have h1 := mul_lt_mul_of_pos_left' h21_pos h12_lt
    rw [mul_one'] at h1
    exact OrderedField.lt_trans _ _ _ h1 h21_lt
  exact not_le_of_gt' hmul_lt hge1

/-- Theorem A7: Asymmetric Strain Replacement Criterion:
    for `1 < R_1 < R_2`, variant 2 always invades (`1 < R_{2|1}`), and completely replaces
    strain 1 (`R_{1|2} < 1`) iff `σ_{21} < σ_{21}^crit`. -/
theorem asymmetric_strain_replacement_iff
    (mu omega gamma1 gamma2 R1 R2 sigma12 sigma21 : K)
    (hmu : 0 < mu) (homega : 0 ≤ omega) (hgamma1 : 0 < gamma1) (hgamma2 : 0 < gamma2)
    (hR1_gt1 : 1 < R1) (hR1_lt_R2 : R1 < R2) (hs12 : 0 ≤ sigma12) :
    1 < invasionR mu omega gamma1 R1 R2 sigma12 ∧
    (invasionR mu omega gamma2 R2 R1 sigma21 < 1 ↔ sigma21 < criticalEscape mu omega gamma2 R2 R1) := by
  have hR1_pos : 0 < R1 := OrderedField.lt_trans 0 1 R1 zero_lt_one' hR1_gt1
  have hR2_gt1 : 1 < R2 := OrderedField.lt_trans 1 R1 R2 hR1_gt1 hR1_lt_R2
  have hR2_pos : 0 < R2 := OrderedField.lt_trans 0 1 R2 zero_lt_one' hR2_gt1
  have hmo : 0 < mu + omega := add_pos_of_pos_of_nonneg' hmu homega
  have hk1 : 0 < convalescentFrac mu omega gamma1 := div_pos' hgamma1 (add_pos' hmo hgamma1)
  have hk2 : 0 < convalescentFrac mu omega gamma2 := div_pos' hgamma2 (add_pos' hmo hgamma2)
  constructor
  · rw [invasionR_factored mu omega gamma1 R1 R2 sigma12 (ne_of_gt' hR1_pos)]
    have hf1 : 1 ≤ 1 + sigma12 * convalescentFrac mu omega gamma1 * (R1 - 1) := by
      have h := add_le_add_left' 1 (mul_nonneg' (mul_nonneg' hs12 (le_of_lt' hk1)) (le_of_lt' (sub_pos_of_lt' hR1_gt1)))
      rw [add_zero'] at h; exact h
    have hrat : 1 < R2 / R1 := by rw [lt_div_iff_of_pos' hR1_pos, one_mul']; exact hR1_lt_R2
    have hmul := mul_le_mul_of_nonneg_left' (le_of_lt' (div_pos' hR2_pos hR1_pos)) hf1
    rw [mul_one'] at hmul
    exact lt_of_lt_of_le' hrat hmul
  · have hden : 0 < convalescentFrac mu omega gamma2 * R1 * (R2 - 1) :=
      mul_pos' (mul_pos' hk2 hR1_pos) (sub_pos_of_lt' hR2_gt1)
    rw [invasionR_factored mu omega gamma2 R2 R1 sigma21 (ne_of_gt' hR2_pos)]
    unfold criticalEscape
    rw [lt_div_iff_of_pos' hden]
    have hmul_div : (R1 / R2) * (1 + sigma21 * convalescentFrac mu omega gamma2 * (R2 - 1)) =
        (R1 * (1 + sigma21 * convalescentFrac mu omega gamma2 * (R2 - 1))) / R2 := by
      change (R1 * OrderedField.inv R2) * _ = (R1 * _) * OrderedField.inv R2
      rw [mul_assoc', mul_comm' (OrderedField.inv R2), ← mul_assoc']
    rw [hmul_div, div_lt_iff_of_pos' hR2_pos, one_mul']
    have hgap :
        R2 - R1 * (1 + sigma21 * convalescentFrac mu omega gamma2 * (R2 - 1)) =
        (R2 - R1) - sigma21 * (convalescentFrac mu omega gamma2 * R1 * (R2 - 1)) := by
      have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
      let ev : Nat → K := fun
        | 0 => R2 | 1 => R1 | 2 => sigma21 | 3 => convalescentFrac mu omega gamma2 | _ => 0
      have h := poly_eq_of_norm ev
        (PExpr.var 0 -p PExpr.var 1 *p (PExpr.const 1 +p PExpr.var 2 *p PExpr.var 3 *p (PExpr.var 0 -p PExpr.const 1)))
        ((PExpr.var 0 -p PExpr.var 1) -p PExpr.var 2 *p (PExpr.var 3 *p PExpr.var 1 *p (PExpr.var 0 -p PExpr.const 1))) rfl
      simpa [evalPExpr, ev, h1'] using h
    constructor
    · intro h; have hp := sub_pos_of_lt' h; rw [hgap] at hp; exact lt_of_sub_pos' hp
    · intro h; have hp := sub_pos_of_lt' h; rw [← hgap] at hp; exact lt_of_sub_pos' hp

/-! ## Section 5: Part B — Hospital-Capacity-Saturation SIRS Equilibria & Backward Bifurcation -/

/-- Theorem B1: Exact quadratic expansion `hospitalPoly = a_2 I^2 + a_1 I + a_0`. -/
theorem hospital_poly_quadratic_expansion (mu omega g0 gh b beta I : K) :
    hospitalPoly mu omega g0 gh b beta I =
      hospA2 mu omega g0 b beta * I * I +
      hospA1 mu omega g0 gh b beta * I +
      hospA0 mu omega g0 gh beta := by
  unfold hospitalPoly hospA2 hospA1 hospA0
  have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
  let ev : Nat → K := fun
    | 0 => mu | 1 => omega | 2 => g0 | 3 => gh | 4 => b | 5 => beta | 6 => I | _ => 0
  have h := poly_eq_of_norm ev
    ((PExpr.var 0 +p PExpr.var 1) *p ((PExpr.var 0 +p PExpr.var 2) *p (PExpr.const 1 +p PExpr.var 4 *p PExpr.var 6) +p PExpr.var 3) +p
     PExpr.var 5 *p PExpr.var 6 *p ((PExpr.var 0 +p PExpr.var 1 +p PExpr.var 2) *p (PExpr.const 1 +p PExpr.var 4 *p PExpr.var 6) +p PExpr.var 3) -p
     PExpr.var 5 *p (PExpr.var 0 +p PExpr.var 1) *p (PExpr.const 1 +p PExpr.var 4 *p PExpr.var 6))
    ((PExpr.var 5 *p PExpr.var 4 *p (PExpr.var 0 +p PExpr.var 1 +p PExpr.var 2)) *p PExpr.var 6 *p PExpr.var 6 +p
     ((PExpr.var 0 +p PExpr.var 1) *p PExpr.var 4 *p (PExpr.var 0 +p PExpr.var 2 -p PExpr.var 5) +p
      PExpr.var 5 *p (PExpr.var 0 +p PExpr.var 1 +p PExpr.var 2 +p PExpr.var 3)) *p PExpr.var 6 +p
     (PExpr.var 0 +p PExpr.var 1) *p (PExpr.var 0 +p PExpr.var 2 +p PExpr.var 3 -p PExpr.var 5)) rfl
  simpa [evalPExpr, ev, h1'] using h

/-- Helper: multiplying the hospital fixed-point residual by `β (μ + ω) (1 + b I)` yields `hospitalPoly`. -/
theorem hospital_fp_scaled_identity (mu omega g0 gh b beta I : K)
    (hmo : mu + omega ≠ 0) (hbeta : beta ≠ 0) (h1bI : 1 + b * I ≠ 0) :
    (beta * (mu + omega) * (1 + b * I)) *
      (((mu + effRecovery g0 gh b I) / beta + I * (1 + effRecovery g0 gh b I / (mu + omega))) - 1) =
      hospitalPoly mu omega g0 gh b beta I := by
  unfold effRecovery hospitalPoly
  have ht1 : (beta * (mu + omega) * (1 + b * I)) * ((mu + (g0 + gh / (1 + b * I))) / beta) =
      (mu + omega) * ((mu + g0) * (1 + b * I) + gh) := by
    have h1 : (beta * (mu + omega) * (1 + b * I)) * ((mu + (g0 + gh / (1 + b * I))) / beta) =
        ((mu + omega) * (1 + b * I)) * (beta * ((mu + (g0 + gh / (1 + b * I))) / beta)) := by
      let ev : Nat → K := fun
        | 0 => beta | 1 => mu + omega | 2 => 1 + b * I
        | 3 => (mu + (g0 + gh / (1 + b * I))) / beta | _ => 0
      exact poly_eq_of_norm ev
        ((PExpr.var 0 *p PExpr.var 1 *p PExpr.var 2) *p PExpr.var 3)
        ((PExpr.var 1 *p PExpr.var 2) *p (PExpr.var 0 *p PExpr.var 3)) rfl
    rw [h1, mul_div_cancel' _ hbeta, mul_assoc', mul_add' (1 + b * I), mul_add' (1 + b * I), mul_div_cancel' gh h1bI]
    let ev : Nat → K := fun | 0 => mu + omega | 1 => 1 + b * I | 2 => mu | 3 => g0 | 4 => gh | _ => 0
    exact poly_eq_of_norm ev
      (PExpr.var 0 *p (PExpr.var 1 *p PExpr.var 2 +p (PExpr.var 1 *p PExpr.var 3 +p PExpr.var 4)))
      (PExpr.var 0 *p ((PExpr.var 2 +p PExpr.var 3) *p PExpr.var 1 +p PExpr.var 4)) rfl
  have ht2 : (beta * (mu + omega) * (1 + b * I)) * (I * (1 + (g0 + gh / (1 + b * I)) / (mu + omega))) =
      beta * I * ((mu + omega + g0) * (1 + b * I) + gh) := by
    have h1 : (mu + omega) * (1 + (g0 + gh / (1 + b * I)) / (mu + omega)) =
        (mu + omega) + (g0 + gh / (1 + b * I)) := by
      rw [mul_add', mul_one', mul_div_cancel' _ hmo]
    have h2 : (1 + b * I) * ((mu + omega) + (g0 + gh / (1 + b * I))) =
        (mu + omega + g0) * (1 + b * I) + gh := by
      rw [mul_add' (1 + b * I) (mu + omega), mul_add' (1 + b * I) g0, mul_div_cancel' gh h1bI]
      let ev : Nat → K := fun | 0 => 1 + b * I | 1 => mu + omega | 2 => g0 | 3 => gh | _ => 0
      exact poly_eq_of_norm ev
        (PExpr.var 0 *p PExpr.var 1 +p (PExpr.var 0 *p PExpr.var 2 +p PExpr.var 3))
        ((PExpr.var 1 +p PExpr.var 2) *p PExpr.var 0 +p PExpr.var 3) rfl
    calc (beta * (mu + omega) * (1 + b * I)) * (I * (1 + (g0 + gh / (1 + b * I)) / (mu + omega)))
        = (beta * I) * ((1 + b * I) * ((mu + omega) * (1 + (g0 + gh / (1 + b * I)) / (mu + omega)))) := by
          let ev : Nat → K := fun
            | 0 => beta | 1 => mu + omega | 2 => 1 + b * I | 3 => I
            | 4 => 1 + (g0 + gh / (1 + b * I)) / (mu + omega) | _ => 0
          exact poly_eq_of_norm ev
            ((PExpr.var 0 *p PExpr.var 1 *p PExpr.var 2) *p (PExpr.var 3 *p PExpr.var 4))
            ((PExpr.var 0 *p PExpr.var 3) *p (PExpr.var 2 *p (PExpr.var 1 *p PExpr.var 4))) rfl
      _ = beta * I * ((mu + omega + g0) * (1 + b * I) + gh) := by rw [h1, h2]
  rw [mul_sub', mul_add', mul_one', ht1, ht2]

/-- Theorem B2: Exact fixed-point equivalence (`>` ↔ `0 < hospitalPoly` and `=` ↔ `hospitalPoly = 0`). -/
theorem hospital_fixed_point_iff (mu omega g0 gh b beta I : K)
    (hmu : 0 < mu) (homega : 0 ≤ omega) (hb : 0 ≤ b) (hbeta : 0 < beta) (hI : 0 < I) :
    (1 < (mu + effRecovery g0 gh b I) / beta + I * (1 + effRecovery g0 gh b I / (mu + omega)) ↔
      0 < hospitalPoly mu omega g0 gh b beta I) ∧
    ((mu + effRecovery g0 gh b I) / beta + I * (1 + effRecovery g0 gh b I / (mu + omega)) = 1 ↔
      hospitalPoly mu omega g0 gh b beta I = 0) := by
  have hmo : 0 < mu + omega := add_pos_of_pos_of_nonneg' hmu homega
  have h1bI : 0 < 1 + b * I := add_pos_of_pos_of_nonneg' zero_lt_one' (mul_nonneg' hb (le_of_lt' hI))
  have hscale_pos : 0 < beta * (mu + omega) * (1 + b * I) := mul_pos' (mul_pos' hbeta hmo) h1bI
  have hid := hospital_fp_scaled_identity mu omega g0 gh b beta I (ne_of_gt' hmo) (ne_of_gt' hbeta) (ne_of_gt' h1bI)
  constructor
  · constructor
    · intro h
      rw [← hid]
      exact mul_pos' hscale_pos (sub_pos_of_lt' h)
    · intro h
      rw [← hid] at h
      have hinv := inv_pos' hscale_pos
      have h2 := mul_lt_mul_of_pos_left' hinv h
      rw [mul_zero', ← mul_assoc', inv_mul_cancel' (ne_of_gt' hscale_pos), one_mul'] at h2
      exact lt_of_sub_pos' h2
  · constructor
    · intro h; rw [← hid, h, sub_self', mul_zero']
    · intro h
      rw [← hid] at h
      rcases mul_eq_zero_iff'.mp h with h0 | hs
      · exact False.elim (ne_of_gt' hscale_pos h0)
      · have h3 := congrArg (fun z => z + 1) hs
        rw [zero_add', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero'] at h3
        exact h3

/-- Theorem B3: Exact threshold identity for `a_1` at `R_0^hosp = 1`:
    `a_1 = (μ + ω) γ_h (b_crit - b)`. -/
theorem hospital_a1_at_threshold_identity (mu omega g0 gh b beta : K)
    (hmu : 0 < mu) (homega : 0 ≤ omega) (hg0 : 0 ≤ g0) (hgh : 0 < gh)
    (hR0 : hospitalR0 beta mu g0 gh = 1) :
    hospA1 mu omega g0 gh b beta =
      (mu + omega) * gh * (criticalHospitalSaturation mu omega g0 gh - b) := by
  have hmo : 0 < mu + omega := add_pos_of_pos_of_nonneg' hmu homega
  have hdfull : 0 < mu + g0 + gh := add_pos' (add_pos_of_pos_of_nonneg' hmu hg0) hgh
  have hbeta_eq : beta = mu + g0 + gh := by
    unfold hospitalR0 at hR0
    rw [div_eq_iff_of_ne_zero' (ne_of_gt' hdfull), one_mul'] at hR0
    exact hR0
  unfold hospA1 criticalHospitalSaturation
  rw [hbeta_eq, mul_sub' ((mu + omega) * gh), mul_div_cancel' _ (ne_of_gt' (mul_pos' hmo hgh))]
  let ev : Nat → K := fun | 0 => mu | 1 => omega | 2 => g0 | 3 => gh | 4 => b | _ => 0
  exact poly_eq_of_norm ev
    ((PExpr.var 0 +p PExpr.var 1) *p PExpr.var 4 *p (PExpr.var 0 +p PExpr.var 2 -p (PExpr.var 0 +p PExpr.var 2 +p PExpr.var 3)) +p
     (PExpr.var 0 +p PExpr.var 2 +p PExpr.var 3) *p (PExpr.var 0 +p PExpr.var 1 +p PExpr.var 2 +p PExpr.var 3))
    ((PExpr.var 0 +p PExpr.var 2 +p PExpr.var 3) *p (PExpr.var 0 +p PExpr.var 1 +p PExpr.var 2 +p PExpr.var 3) -p
     (PExpr.var 0 +p PExpr.var 1) *p PExpr.var 3 *p PExpr.var 4) rfl

/-- Theorem B4 (Main Hospital-Capacity Forward-Bifurcation Theorem):
    if `R_0^hosp ≤ 1` and hospital saturation satisfies `b ≤ b_crit`, then `0 < hospitalPoly`
    for EVERY `I > 0` — globally eliminating all sub-threshold hospital-collapse equilibria. -/
theorem hospital_global_forward_no_subthreshold_eq (mu omega g0 gh b beta I : K)
    (hmu : 0 < mu) (homega : 0 ≤ omega) (hg0 : 0 ≤ g0) (hgh : 0 < gh)
    (hb : 0 ≤ b) (hbeta : 0 < beta) (hI : 0 < I)
    (hR0 : hospitalR0 beta mu g0 gh ≤ 1)
    (hcap : b ≤ criticalHospitalSaturation mu omega g0 gh) :
    0 < hospitalPoly mu omega g0 gh b beta I := by
  have hmo : 0 < mu + omega := add_pos_of_pos_of_nonneg' hmu homega
  have hdfull : 0 < mu + g0 + gh := add_pos' (add_pos_of_pos_of_nonneg' hmu hg0) hgh
  have hbeta_le : beta ≤ mu + g0 + gh := by
    unfold hospitalR0 at hR0
    rw [div_le_iff_of_pos' hdfull, one_mul'] at hR0
    exact hR0
  -- At threshold beta_star = mu + g0 + gh, hospitalPoly > 0 for all I > 0
  let beta_star := mu + g0 + gh
  have hR0_star : hospitalR0 beta_star mu g0 gh = 1 := by
    unfold hospitalR0
    rw [div_eq_iff_of_ne_zero' (ne_of_gt' hdfull), one_mul']
  have hP_star_pos : 0 < hospitalPoly mu omega g0 gh b beta_star I := by
    rw [hospital_poly_quadratic_expansion]
    have ha0 : hospA0 mu omega g0 gh beta_star = 0 := by
      unfold hospA0; rw [sub_self', mul_zero']
    have ha1_eq := hospital_a1_at_threshold_identity mu omega g0 gh b beta_star hmu homega hg0 hgh hR0_star
    have ha1_nn : 0 ≤ hospA1 mu omega g0 gh b beta_star := by
      rw [ha1_eq]; exact mul_nonneg' (mul_nonneg' (le_of_lt' hmo) (le_of_lt' hgh)) (sub_nonneg_of_le' hcap)
    have ha2_nn : 0 ≤ hospA2 mu omega g0 b beta_star := by
      unfold hospA2
      exact mul_nonneg' (mul_nonneg' (le_of_lt' hdfull) hb) (le_of_lt' (add_pos_of_pos_of_nonneg' hmo hg0))
    rw [ha0, add_zero']
    by_cases hb0 : b = 0
    · have hbcrit_pos : 0 < criticalHospitalSaturation mu omega g0 gh := by
        unfold criticalHospitalSaturation
        exact div_pos' (mul_pos' hdfull (add_pos' (add_pos_of_pos_of_nonneg' hmo hg0) hgh)) (mul_pos' hmo hgh)
      have ha1_pos : 0 < hospA1 mu omega g0 gh b beta_star := by
        rw [ha1_eq, hb0, sub_zero']
        exact mul_pos' (mul_pos' hmo hgh) hbcrit_pos
      exact add_pos_of_nonneg_of_pos' (mul_nonneg' (mul_nonneg' ha2_nn (le_of_lt' hI)) (le_of_lt' hI)) (mul_pos' ha1_pos hI)
    · have hbp : 0 < b := by
        rcases (OrderedField.le_iff_lt_or_eq 0 b).mp hb with h | h
        · exact h
        · exact False.elim (hb0 h.symm)
      have ha2_pos : 0 < hospA2 mu omega g0 b beta_star := by
        unfold hospA2
        exact mul_pos' (mul_pos' hdfull hbp) (add_pos_of_pos_of_nonneg' hmo hg0)
      exact add_pos_of_pos_of_nonneg' (mul_pos' (mul_pos' ha2_pos hI) hI) (mul_nonneg' ha1_nn (le_of_lt' hI))
  -- Transfer via fixed-point monotonicity in beta ≤ beta_star
  have hfp_star := (hospital_fixed_point_iff mu omega g0 gh b beta_star I hmu homega hb hdfull hI).1.mpr hP_star_pos
  apply (hospital_fixed_point_iff mu omega g0 gh b beta I hmu homega hb hbeta hI).1.mp
  have h1bI : 0 < 1 + b * I := add_pos_of_pos_of_nonneg' zero_lt_one' (mul_nonneg' hb (le_of_lt' hI))
  have hnum_pos : 0 < mu + effRecovery g0 gh b I := by
    unfold effRecovery
    exact add_pos' hmu (add_pos_of_nonneg_of_pos' hg0 (div_pos' hgh h1bI))
  have hdiv_le : (mu + effRecovery g0 gh b I) / beta_star ≤ (mu + effRecovery g0 gh b I) / beta := by
    rw [div_le_div_iff' hdfull hbeta]
    exact mul_le_mul_of_nonneg_left' (le_of_lt' hnum_pos) hbeta_le
  have hsum_le := add_le_add_right' (I * (1 + effRecovery g0 gh b I / (mu + omega))) hdiv_le
  exact lt_of_lt_of_le' hfp_star hsum_le

/-- Theorem B5: Converse at threshold `R_0^hosp = 1`: when `b_crit < b`,
    `I_1 = -a_1 / a_2 ∈ (0, 1)` is an exact positive endemic equilibrium at `R_0^hosp = 1`. -/
theorem hospital_backward_bifurcation_threshold_root (mu omega g0 gh b beta : K)
    (hmu : 0 < mu) (homega : 0 ≤ omega) (hg0 : 0 ≤ g0) (hgh : 0 < gh)
    (hR0 : hospitalR0 beta mu g0 gh = 1)
    (hover : criticalHospitalSaturation mu omega g0 gh < b) :
    let a2 := hospA2 mu omega g0 b beta
    let a1 := hospA1 mu omega g0 gh b beta
    0 < a2 ∧ a1 < 0 ∧ 0 < -a1 / a2 ∧ -a1 / a2 < 1 ∧
    hospitalPoly mu omega g0 gh b beta (-a1 / a2) = 0 := by
  dsimp only
  have hmo : 0 < mu + omega := add_pos_of_pos_of_nonneg' hmu homega
  have hdfull : 0 < mu + g0 + gh := add_pos' (add_pos_of_pos_of_nonneg' hmu hg0) hgh
  have hbeta_eq : beta = mu + g0 + gh := by
    unfold hospitalR0 at hR0
    rw [div_eq_iff_of_ne_zero' (ne_of_gt' hdfull), one_mul'] at hR0
    exact hR0
  have hbeta_pos : 0 < beta := by rw [hbeta_eq]; exact hdfull
  have hbcrit_pos : 0 < criticalHospitalSaturation mu omega g0 gh := by
    unfold criticalHospitalSaturation
    exact div_pos' (mul_pos' hdfull (add_pos' (add_pos_of_pos_of_nonneg' hmo hg0) hgh)) (mul_pos' hmo hgh)
  have hb_pos : 0 < b := OrderedField.lt_trans 0 _ b hbcrit_pos hover
  have ha2_pos : 0 < hospA2 mu omega g0 b beta := by
    unfold hospA2
    exact mul_pos' (mul_pos' hbeta_pos hb_pos) (add_pos_of_pos_of_nonneg' hmo hg0)
  have ha1_eq := hospital_a1_at_threshold_identity mu omega g0 gh b beta hmu homega hg0 hgh hR0
  have ha1_neg : hospA1 mu omega g0 gh b beta < 0 := by
    rw [ha1_eq]
    have hneg : criticalHospitalSaturation mu omega g0 gh - b < 0 := by
      have heq : criticalHospitalSaturation mu omega g0 gh - b = -(b - criticalHospitalSaturation mu omega g0 gh) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, neg_add', neg_neg', add_comm']
      rw [heq]; exact neg_lt_zero_of_pos' (sub_pos_of_lt' hover)
    have hmul := mul_lt_mul_of_pos_left' (mul_pos' hmo hgh) hneg
    rw [mul_zero'] at hmul; exact hmul
  have ha0 : hospA0 mu omega g0 gh beta = 0 := by
    unfold hospA0; rw [hbeta_eq, sub_self', mul_zero']
  have hP1 : 0 < hospitalPoly mu omega g0 gh b beta 1 := by
    unfold hospitalPoly
    rw [mul_one', mul_one']
    have hid :
        (mu + omega) * ((mu + g0) * (1 + b) + gh) + beta * ((mu + omega + g0) * (1 + b) + gh) -
        beta * (mu + omega) * (1 + b) =
        (mu + omega) * ((mu + g0) * (1 + b) + gh) + beta * (g0 * (1 + b) + gh) := by
      have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
      let ev : Nat → K := fun | 0 => mu + omega | 1 => mu + g0 | 2 => b | 3 => gh | 4 => beta | 5 => g0 | _ => 0
      have h := poly_eq_of_norm ev
        (PExpr.var 0 *p (PExpr.var 1 *p (PExpr.const 1 +p PExpr.var 2) +p PExpr.var 3) +p
         PExpr.var 4 *p ((PExpr.var 0 +p PExpr.var 5) *p (PExpr.const 1 +p PExpr.var 2) +p PExpr.var 3) -p
         PExpr.var 4 *p PExpr.var 0 *p (PExpr.const 1 +p PExpr.var 2))
        (PExpr.var 0 *p (PExpr.var 1 *p (PExpr.const 1 +p PExpr.var 2) +p PExpr.var 3) +p
         PExpr.var 4 *p (PExpr.var 5 *p (PExpr.const 1 +p PExpr.var 2) +p PExpr.var 3)) rfl
      simpa [evalPExpr, ev, h1'] using h
    rw [hid]
    exact add_pos'
      (mul_pos' hmo (add_pos' (mul_pos' (add_pos_of_pos_of_nonneg' hmu hg0) (add_pos' zero_lt_one' hb_pos)) hgh))
      (mul_pos' hbeta_pos (add_pos_of_nonneg_of_pos' (mul_nonneg' hg0 (le_of_lt' (add_pos' zero_lt_one' hb_pos))) hgh))
  have hP1_exp : hospA2 mu omega g0 b beta + hospA1 mu omega g0 gh b beta =
      hospitalPoly mu omega g0 gh b beta 1 := by
    rw [hospital_poly_quadratic_expansion, mul_one', mul_one', mul_one', ha0, add_zero']
  have hroot_pos : 0 < -(hospA1 mu omega g0 gh b beta) / hospA2 mu omega g0 b beta :=
    div_pos' (neg_pos_of_neg' ha1_neg) ha2_pos
  have hroot_lt1 : -(hospA1 mu omega g0 gh b beta) / hospA2 mu omega g0 b beta < 1 := by
    rw [div_lt_iff_of_pos' ha2_pos, one_mul']
    apply lt_of_sub_pos'
    rw [sub_eq_add_neg, neg_neg', hP1_exp]
    exact hP1
  refine ⟨ha2_pos, ha1_neg, hroot_pos, hroot_lt1, ?_⟩
  rw [hospital_poly_quadratic_expansion, ha0, add_zero']
  have hmul : hospA2 mu omega g0 b beta * (-(hospA1 mu omega g0 gh b beta) / hospA2 mu omega g0 b beta) =
      -(hospA1 mu omega g0 gh b beta) := mul_div_cancel' _ (ne_of_gt' ha2_pos)
  rw [hmul, neg_mul', neg_add_cancel']

/-- Theorem B6: Sub-threshold bistability (Vieta positivity):
    for `a_2 > 0, a_1 < 0, a_0 > 0`, any two distinct roots `I_1 ≠ I_2` satisfy `0 < I_1 ∧ 0 < I_2`. -/
theorem hospital_subthreshold_bistability_positive_roots (a2 a1 a0 I1 I2 : K)
    (ha2 : 0 < a2) (ha1 : a1 < 0) (ha0 : 0 < a0) (hne : I1 ≠ I2)
    (h1 : a2 * I1 * I1 + a1 * I1 + a0 = 0)
    (h2 : a2 * I2 * I2 + a1 * I2 + a0 = 0) :
    I1 + I2 = -a1 / a2 ∧ I1 * I2 = a0 / a2 ∧ 0 < I1 ∧ 0 < I2 := by
  have hdiff : (I1 - I2) * (a2 * (I1 + I2) + a1) = 0 := by
    have hid : (I1 - I2) * (a2 * (I1 + I2) + a1) =
        (a2 * I1 * I1 + a1 * I1 + a0) - (a2 * I2 * I2 + a1 * I2 + a0) := by
      let ev : Nat → K := fun | 0 => a2 | 1 => a1 | 2 => a0 | 3 => I1 | 4 => I2 | _ => 0
      exact poly_eq_of_norm ev
        ((PExpr.var 3 -p PExpr.var 4) *p (PExpr.var 0 *p (PExpr.var 3 +p PExpr.var 4) +p PExpr.var 1))
        ((PExpr.var 0 *p PExpr.var 3 *p PExpr.var 3 +p PExpr.var 1 *p PExpr.var 3 +p PExpr.var 2) -p
         (PExpr.var 0 *p PExpr.var 4 *p PExpr.var 4 +p PExpr.var 1 *p PExpr.var 4 +p PExpr.var 2)) rfl
    rw [hid, h1, h2, sub_self']
  have hI_ne : I1 - I2 ≠ 0 := fun h0 => by
    have h3 := congrArg (fun z => z + I2) h0
    rw [zero_add', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero'] at h3
    exact hne h3
  have hlin : a2 * (I1 + I2) + a1 = 0 := by
    rcases mul_eq_zero_iff'.mp hdiff with h0 | hs
    · exact False.elim (hI_ne h0)
    · exact hs
  have hsum : I1 + I2 = -a1 / a2 := by
    rw [eq_comm, div_eq_iff_of_ne_zero' (ne_of_gt' ha2)]
    have h3 := congrArg (fun z => z + (-a1)) hlin
    rw [zero_add', add_assoc', add_neg_cancel', add_zero'] at h3
    rw [mul_comm' (I1 + I2) a2, h3]
  have hprod : I1 * I2 = a0 / a2 := by
    rw [eq_comm, div_eq_iff_of_ne_zero' (ne_of_gt' ha2)]
    have ha1_eq : a1 = -(a2 * (I1 + I2)) := by
      have h3 := congrArg (fun z => z + -(a2 * (I1 + I2))) hlin
      rw [zero_add', add_comm' (a2 * (I1 + I2)), add_assoc', add_neg_cancel', add_zero'] at h3
      exact h3
    have hsub : a2 * I1 * I1 + -(a2 * (I1 + I2)) * I1 + a0 = a0 - (I1 * I2) * a2 := by
      let ev : Nat → K := fun | 0 => a2 | 1 => a0 | 2 => I1 | 3 => I2 | _ => 0
      exact poly_eq_of_norm ev
        (PExpr.var 0 *p PExpr.var 2 *p PExpr.var 2 +p PExpr.neg (PExpr.var 0 *p (PExpr.var 2 +p PExpr.var 3)) *p PExpr.var 2 +p PExpr.var 1)
        (PExpr.var 1 -p (PExpr.var 2 *p PExpr.var 3) *p PExpr.var 0) rfl
    rw [ha1_eq, hsub] at h1
    have h3 := congrArg (fun z => z + (I1 * I2) * a2) h1
    rw [zero_add', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero'] at h3
    exact h3
  have hsum_pos : 0 < I1 + I2 := by rw [hsum]; exact div_pos' (neg_pos_of_neg' ha1) ha2
  have hprod_pos : 0 < I1 * I2 := by rw [hprod]; exact div_pos' ha0 ha2
  have hI1_pos : 0 < I1 := by
    by_cases hle : I1 ≤ 0
    · rcases (OrderedField.le_iff_lt_or_eq I1 0).mp hle with hlt | heq
      · have hI2_neg : I2 < 0 := by
          by_cases h2nn : 0 ≤ I2
          · have hmul : I1 * I2 ≤ 0 := by
              have h := mul_le_mul_of_nonneg_right' h2nn (le_of_lt' hlt); rw [zero_mul'] at h; exact h
            exact False.elim (not_le_of_gt' hprod_pos hmul)
          · exact lt_of_not_le' h2nn
        have hsum_neg : I1 + I2 < 0 := by
          have h := add_lt_add_left' I1 hI2_neg
          rw [add_zero'] at h; exact OrderedField.lt_trans (I1 + I2) I1 0 h hlt
        exact False.elim (OrderedField.lt_irrefl 0 (OrderedField.lt_trans 0 (I1 + I2) 0 hsum_pos hsum_neg))
      · rw [heq, zero_mul'] at hprod_pos; exact False.elim (OrderedField.lt_irrefl 0 hprod_pos)
    · exact lt_of_not_le' hle
  have hI2_pos : 0 < I2 := by
    by_cases hle : I2 ≤ 0
    · have hmul : I1 * I2 ≤ 0 := by
        have h := mul_le_mul_of_nonneg_left' (le_of_lt' hI1_pos) hle; rw [mul_zero'] at h; exact h
      exact False.elim (not_le_of_gt' hprod_pos hmul)
    · exact lt_of_not_le' hle
  exact ⟨hsum, hprod, hI1_pos, hI2_pos⟩

/-- Theorem B7: Supercritical uniqueness (`R_0^hosp > 1`):
    `P_hosp(0) < 0 < P_hosp(1)` and at most one positive endemic equilibrium `I^* > 0` exists. -/
theorem hospital_supercritical_uniqueness (mu omega g0 gh b beta I1 I2 : K)
    (hmu : 0 < mu) (homega : 0 ≤ omega) (hg0 : 0 ≤ g0) (hgh : 0 < gh)
    (hb : 0 ≤ b) (hR0 : 1 < hospitalR0 beta mu g0 gh)
    (hI1 : 0 < I1) (hI2 : 0 < I2)
    (heq1 : hospitalPoly mu omega g0 gh b beta I1 = 0)
    (heq2 : hospitalPoly mu omega g0 gh b beta I2 = 0) :
    hospitalPoly mu omega g0 gh b beta 0 < 0 ∧
    0 < hospitalPoly mu omega g0 gh b beta 1 ∧
    I1 = I2 := by
  have hmo : 0 < mu + omega := add_pos_of_pos_of_nonneg' hmu homega
  have hdfull : 0 < mu + g0 + gh := add_pos' (add_pos_of_pos_of_nonneg' hmu hg0) hgh
  have hbeta_gt : mu + g0 + gh < beta := by
    unfold hospitalR0 at hR0
    rw [lt_div_iff_of_pos' hdfull, one_mul'] at hR0; exact hR0
  have hbeta_pos : 0 < beta := OrderedField.lt_trans 0 _ beta hdfull hbeta_gt
  have ha0_neg : hospA0 mu omega g0 gh beta < 0 := by
    unfold hospA0
    have hneg : mu + g0 + gh - beta < 0 := by
      have heq : mu + g0 + gh - beta = -(beta - (mu + g0 + gh)) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, neg_add', neg_neg', add_comm']
      rw [heq]; exact neg_lt_zero_of_pos' (sub_pos_of_lt' hbeta_gt)
    have hmul := mul_lt_mul_of_pos_left' hmo hneg
    rw [mul_zero'] at hmul; exact hmul
  have hP0 : hospitalPoly mu omega g0 gh b beta 0 < 0 := by
    rw [hospital_poly_quadratic_expansion, mul_zero', mul_zero', zero_add', zero_add']
    exact ha0_neg
  have hP1 : 0 < hospitalPoly mu omega g0 gh b beta 1 := by
    unfold hospitalPoly
    rw [mul_one', mul_one']
    have hid :
        (mu + omega) * ((mu + g0) * (1 + b) + gh) + beta * ((mu + omega + g0) * (1 + b) + gh) -
        beta * (mu + omega) * (1 + b) =
        (mu + omega) * ((mu + g0) * (1 + b) + gh) + beta * (g0 * (1 + b) + gh) := by
      have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
      let ev : Nat → K := fun | 0 => mu + omega | 1 => mu + g0 | 2 => b | 3 => gh | 4 => beta | 5 => g0 | _ => 0
      have h := poly_eq_of_norm ev
        (PExpr.var 0 *p (PExpr.var 1 *p (PExpr.const 1 +p PExpr.var 2) +p PExpr.var 3) +p
         PExpr.var 4 *p ((PExpr.var 0 +p PExpr.var 5) *p (PExpr.const 1 +p PExpr.var 2) +p PExpr.var 3) -p
         PExpr.var 4 *p PExpr.var 0 *p (PExpr.const 1 +p PExpr.var 2))
        (PExpr.var 0 *p (PExpr.var 1 *p (PExpr.const 1 +p PExpr.var 2) +p PExpr.var 3) +p
         PExpr.var 4 *p (PExpr.var 5 *p (PExpr.const 1 +p PExpr.var 2) +p PExpr.var 3)) rfl
      simpa [evalPExpr, ev, h1'] using h
    rw [hid]
    exact add_pos'
      (mul_pos' hmo (add_pos' (mul_pos' (add_pos_of_pos_of_nonneg' hmu hg0) (add_pos_of_pos_of_nonneg' zero_lt_one' hb)) hgh))
      (mul_pos' hbeta_pos (add_pos_of_nonneg_of_pos' (mul_nonneg' hg0 (le_of_lt' (add_pos_of_pos_of_nonneg' zero_lt_one' hb))) hgh))
  have ha2_nn : 0 ≤ hospA2 mu omega g0 b beta := by
    unfold hospA2
    exact mul_nonneg' (mul_nonneg' (le_of_lt' hbeta_pos) hb) (le_of_lt' (add_pos_of_pos_of_nonneg' hmo hg0))
  refine ⟨hP0, hP1, ?_⟩
  by_cases hne : I1 = I2
  · exact hne
  · rw [hospital_poly_quadratic_expansion] at heq1 heq2
    let a2 := hospA2 mu omega g0 b beta
    let a1 := hospA1 mu omega g0 gh b beta
    let a0 := hospA0 mu omega g0 gh beta
    change a2 * I1 * I1 + a1 * I1 + a0 = 0 at heq1
    change a2 * I2 * I2 + a1 * I2 + a0 = 0 at heq2
    have hdiff : (I1 - I2) * (a2 * (I1 + I2) + a1) = 0 := by
      have hid : (I1 - I2) * (a2 * (I1 + I2) + a1) =
          (a2 * I1 * I1 + a1 * I1 + a0) - (a2 * I2 * I2 + a1 * I2 + a0) := by
        let ev : Nat → K := fun | 0 => a2 | 1 => a1 | 2 => a0 | 3 => I1 | 4 => I2 | _ => 0
        exact poly_eq_of_norm ev
          ((PExpr.var 3 -p PExpr.var 4) *p (PExpr.var 0 *p (PExpr.var 3 +p PExpr.var 4) +p PExpr.var 1))
          ((PExpr.var 0 *p PExpr.var 3 *p PExpr.var 3 +p PExpr.var 1 *p PExpr.var 3 +p PExpr.var 2) -p
           (PExpr.var 0 *p PExpr.var 4 *p PExpr.var 4 +p PExpr.var 1 *p PExpr.var 4 +p PExpr.var 2)) rfl
      rw [hid, heq1, heq2, sub_self']
    have hI_ne : I1 - I2 ≠ 0 := fun h0 => by
      have h3 := congrArg (fun z => z + I2) h0
      rw [zero_add', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero'] at h3
      exact hne h3
    have hlin : a2 * (I1 + I2) + a1 = 0 := by
      rcases mul_eq_zero_iff'.mp hdiff with h0 | hs
      · exact False.elim (hI_ne h0)
      · exact hs
    have ha1_eq : a1 = -(a2 * (I1 + I2)) := by
      have h3 := congrArg (fun z => z + -(a2 * (I1 + I2))) hlin
      rw [zero_add', add_comm' (a2 * (I1 + I2)), add_assoc', add_neg_cancel', add_zero'] at h3
      exact h3
    have hsub : a2 * I1 * I1 + -(a2 * (I1 + I2)) * I1 + a0 = a0 - a2 * (I1 * I2) := by
      let ev : Nat → K := fun | 0 => a2 | 1 => a0 | 2 => I1 | 3 => I2 | _ => 0
      exact poly_eq_of_norm ev
        (PExpr.var 0 *p PExpr.var 2 *p PExpr.var 2 +p PExpr.neg (PExpr.var 0 *p (PExpr.var 2 +p PExpr.var 3)) *p PExpr.var 2 +p PExpr.var 1)
        (PExpr.var 1 -p PExpr.var 0 *p (PExpr.var 2 *p PExpr.var 3)) rfl
    rw [ha1_eq, hsub] at heq1
    have hneg : a0 - a2 * (I1 * I2) < 0 := by
      have hnn : 0 ≤ a2 * (I1 * I2) := mul_nonneg' ha2_nn (le_of_lt' (mul_pos' hI1 hI2))
      have h1 := add_le_add_left' a0 (neg_nonpos_of_nonneg' hnn)
      rw [add_zero'] at h1
      have h2 : a0 - a2 * (I1 * I2) ≤ a0 := by rw [sub_eq_add_neg]; exact h1
      exact lt_of_le_of_lt' h2 ha0_neg
    exact False.elim (ne_of_gt' (neg_pos_of_neg' hneg) (by rw [heq1, neg_zero']))

/-! ## Section 6: Part C — Planar Jacobian Stability, Saddle Collapse, & Hopf Oscillation Criterion -/

/-- Theorem C1 (Exact Jacobian Determinant–Derivative Identity):
    at ANY endemic equilibrium `hospitalPoly ... I = 0` with `1 + b I ≠ 0`,
    `det(J(I)) = (I / (1 + b I)) · (2 a_2 I + a_1)`. -/
theorem hospital_jacobian_det_eq_poly_deriv (mu omega g0 gh b beta I : K)
    (h1bI : 1 + b * I ≠ 0)
    (heq : hospitalPoly mu omega g0 gh b beta I = 0) :
    hospJacDet mu omega g0 gh b beta I =
      (I / (1 + b * I)) * ((1 + 1) * hospA2 mu omega g0 b beta * I + hospA1 mu omega g0 gh b beta) := by
  have hsq_ne : (1 + b * I) * (1 + b * I) ≠ 0 := fun h0 => by
    rcases mul_eq_zero_iff'.mp h0 with h | h <;> exact h1bI h
  apply mul_left_cancel' (a := (1 + b * I) * (1 + b * I)) hsq_ne
  -- Compute LHS * (1 + b I)^2
  have hLHS : ((1 + b * I) * (1 + b * I)) * hospJacDet mu omega g0 gh b beta I =
      I * (beta * (mu + omega + g0) * ((1 + b * I) * (1 + b * I)) + beta * gh - (mu + omega) * b * gh) := by
    unfold hospJacDet hospJac11 hospJac12 hospJac21 hospJac22
    have hc1 : ((1 + b * I) * (1 + b * I)) * (b * gh / ((1 + b * I) * (1 + b * I))) = b * gh :=
      mul_div_cancel' (b * gh) hsq_ne
    have hc2 : ((1 + b * I) * (1 + b * I)) * (gh / ((1 + b * I) * (1 + b * I))) = gh :=
      mul_div_cancel' gh hsq_ne
    have hsplit :
        ((1 + b * I) * (1 + b * I)) *
          (I * (b * gh / ((1 + b * I) * (1 + b * I)) - beta) * -(mu + omega) -
           -(beta * I) * (g0 + gh / ((1 + b * I) * (1 + b * I)))) =
        I * (-(mu + omega)) * (((1 + b * I) * (1 + b * I)) * (b * gh / ((1 + b * I) * (1 + b * I))) -
             beta * ((1 + b * I) * (1 + b * I))) +
        beta * I * (g0 * ((1 + b * I) * (1 + b * I)) +
             ((1 + b * I) * (1 + b * I)) * (gh / ((1 + b * I) * (1 + b * I)))) := by
      let ev : Nat → K := fun
        | 0 => (1 + b * I) * (1 + b * I) | 1 => I
        | 2 => b * gh / ((1 + b * I) * (1 + b * I)) | 3 => beta
        | 4 => mu + omega | 5 => g0 | 6 => gh / ((1 + b * I) * (1 + b * I)) | _ => 0
      exact poly_eq_of_norm ev
        (PExpr.var 0 *p (PExpr.var 1 *p (PExpr.var 2 -p PExpr.var 3) *p PExpr.neg (PExpr.var 4) -p
          PExpr.neg (PExpr.var 3 *p PExpr.var 1) *p (PExpr.var 5 +p PExpr.var 6)))
        (PExpr.var 1 *p PExpr.neg (PExpr.var 4) *p (PExpr.var 0 *p PExpr.var 2 -p PExpr.var 3 *p PExpr.var 0) +p
         PExpr.var 3 *p PExpr.var 1 *p (PExpr.var 5 *p PExpr.var 0 +p PExpr.var 0 *p PExpr.var 6)) rfl
    rw [hsplit, hc1, hc2]
    let ev : Nat → K := fun
      | 0 => (1 + b * I) * (1 + b * I) | 1 => I | 2 => b | 3 => gh | 4 => beta | 5 => mu + omega | 6 => g0 | _ => 0
    exact poly_eq_of_norm ev
      (PExpr.var 1 *p PExpr.neg (PExpr.var 5) *p (PExpr.var 2 *p PExpr.var 3 -p PExpr.var 4 *p PExpr.var 0) +p
       PExpr.var 4 *p PExpr.var 1 *p (PExpr.var 6 *p PExpr.var 0 +p PExpr.var 3))
      (PExpr.var 1 *p (PExpr.var 4 *p (PExpr.var 5 +p PExpr.var 6) *p PExpr.var 0 +p PExpr.var 4 *p PExpr.var 3 -p PExpr.var 5 *p PExpr.var 2 *p PExpr.var 3)) rfl
  -- Compute RHS * (1 + b I)^2
  have hRHS : ((1 + b * I) * (1 + b * I)) *
      ((I / (1 + b * I)) * ((1 + 1) * hospA2 mu omega g0 b beta * I + hospA1 mu omega g0 gh b beta)) =
      I * ((1 + b * I) * ((1 + 1) * hospA2 mu omega g0 b beta * I + hospA1 mu omega g0 gh b beta)) := by
    have hc : (1 + b * I) * (I / (1 + b * I)) = I := mul_div_cancel' I h1bI
    calc ((1 + b * I) * (1 + b * I)) *
          ((I / (1 + b * I)) * ((1 + 1) * hospA2 mu omega g0 b beta * I + hospA1 mu omega g0 gh b beta))
        = ((1 + b * I) * (I / (1 + b * I))) *
          ((1 + b * I) * ((1 + 1) * hospA2 mu omega g0 b beta * I + hospA1 mu omega g0 gh b beta)) := by
          let ev : Nat → K := fun
            | 0 => 1 + b * I | 1 => I / (1 + b * I)
            | 2 => (1 + 1) * hospA2 mu omega g0 b beta * I + hospA1 mu omega g0 gh b beta | _ => 0
          exact poly_eq_of_norm ev
            ((PExpr.var 0 *p PExpr.var 0) *p (PExpr.var 1 *p PExpr.var 2))
            ((PExpr.var 0 *p PExpr.var 1) *p (PExpr.var 0 *p PExpr.var 2)) rfl
      _ = _ := by rw [hc]
  rw [hLHS, hRHS]
  -- Exact polynomial identity: RHS_inner - LHS_inner = b * hospitalPoly = 0!
  have hdiff :
      (1 + b * I) * ((1 + 1) * hospA2 mu omega g0 b beta * I + hospA1 mu omega g0 gh b beta) -
      (beta * (mu + omega + g0) * ((1 + b * I) * (1 + b * I)) + beta * gh - (mu + omega) * b * gh) =
      b * hospitalPoly mu omega g0 gh b beta I := by
    unfold hospA2 hospA1 hospitalPoly
    have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
    let ev : Nat → K := fun
      | 0 => mu | 1 => omega | 2 => g0 | 3 => gh | 4 => b | 5 => beta | 6 => I | _ => 0
    have h := poly_eq_of_norm ev
      ((PExpr.const 1 +p PExpr.var 4 *p PExpr.var 6) *p
        ((PExpr.const 1 +p PExpr.const 1) *p (PExpr.var 5 *p PExpr.var 4 *p (PExpr.var 0 +p PExpr.var 1 +p PExpr.var 2)) *p PExpr.var 6 +p
         ((PExpr.var 0 +p PExpr.var 1) *p PExpr.var 4 *p (PExpr.var 0 +p PExpr.var 2 -p PExpr.var 5) +p
          PExpr.var 5 *p (PExpr.var 0 +p PExpr.var 1 +p PExpr.var 2 +p PExpr.var 3))) -p
       (PExpr.var 5 *p (PExpr.var 0 +p PExpr.var 1 +p PExpr.var 2) *p ((PExpr.const 1 +p PExpr.var 4 *p PExpr.var 6) *p (PExpr.const 1 +p PExpr.var 4 *p PExpr.var 6)) +p
        PExpr.var 5 *p PExpr.var 3 -p (PExpr.var 0 +p PExpr.var 1) *p PExpr.var 4 *p PExpr.var 3))
      (PExpr.var 4 *p ((PExpr.var 0 +p PExpr.var 1) *p ((PExpr.var 0 +p PExpr.var 2) *p (PExpr.const 1 +p PExpr.var 4 *p PExpr.var 6) +p PExpr.var 3) +p
        PExpr.var 5 *p PExpr.var 6 *p ((PExpr.var 0 +p PExpr.var 1 +p PExpr.var 2) *p (PExpr.const 1 +p PExpr.var 4 *p PExpr.var 6) +p PExpr.var 3) -p
        PExpr.var 5 *p (PExpr.var 0 +p PExpr.var 1) *p (PExpr.const 1 +p PExpr.var 4 *p PExpr.var 6))) rfl
    simpa [evalPExpr, ev, h1'] using h
  rw [heq, mul_zero'] at hdiff
  have heq_inner :
      (1 + b * I) * ((1 + 1) * hospA2 mu omega g0 b beta * I + hospA1 mu omega g0 gh b beta) =
      beta * (mu + omega + g0) * ((1 + b * I) * (1 + b * I)) + beta * gh - (mu + omega) * b * gh := by
    have h3 := congrArg (fun z => z + (beta * (mu + omega + g0) * ((1 + b * I) * (1 + b * I)) + beta * gh - (mu + omega) * b * gh)) hdiff
    rw [zero_add', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero'] at h3
    exact h3
  rw [heq_inner]

/-- Theorem C2 (Lower-Branch Saddle Instability & Upper-Branch Positive Determinant):
    whenever two positive sub-threshold endemic equilibria `0 < I_lo < I_hi` coexist (`a_2 > 0`),
    `det(J(I_lo)) < 0` (hyperbolic saddle point!) and `0 < det(J(I_hi))`. -/
theorem hospital_lower_branch_hyperbolic_saddle (mu omega g0 gh b beta I_lo I_hi : K)
    (hmu : 0 < mu) (homega : 0 ≤ omega) (hg0 : 0 ≤ g0) (hb : 0 < b) (hbeta : 0 < beta)
    (hlo : 0 < I_lo) (hlt : I_lo < I_hi)
    (heq_lo : hospitalPoly mu omega g0 gh b beta I_lo = 0)
    (heq_hi : hospitalPoly mu omega g0 gh b beta I_hi = 0) :
    hospJacDet mu omega g0 gh b beta I_lo < 0 ∧
    0 < hospJacDet mu omega g0 gh b beta I_hi := by
  have hhi : 0 < I_hi := OrderedField.lt_trans 0 I_lo I_hi hlo hlt
  have hmo : 0 < mu + omega := add_pos_of_pos_of_nonneg' hmu homega
  have ha2_pos : 0 < hospA2 mu omega g0 b beta := by
    unfold hospA2
    exact mul_pos' (mul_pos' hbeta hb) (add_pos_of_pos_of_nonneg' hmo hg0)
  have h1lo : 0 < 1 + b * I_lo := add_pos' zero_lt_one' (mul_pos' hb hlo)
  have h1hi : 0 < 1 + b * I_hi := add_pos' zero_lt_one' (mul_pos' hb hhi)
  -- From P(I_hi) - P(I_lo) = 0, a1 = -a2 * (I_lo + I_hi)
  have ha1_eq : hospA1 mu omega g0 gh b beta = -(hospA2 mu omega g0 b beta * (I_lo + I_hi)) := by
    rw [hospital_poly_quadratic_expansion] at heq_lo heq_hi
    have hdiff : (I_hi - I_lo) * (hospA2 mu omega g0 b beta * (I_lo + I_hi) + hospA1 mu omega g0 gh b beta) = 0 := by
      have hid : (I_hi - I_lo) * (hospA2 mu omega g0 b beta * (I_lo + I_hi) + hospA1 mu omega g0 gh b beta) =
          (hospA2 mu omega g0 b beta * I_hi * I_hi + hospA1 mu omega g0 gh b beta * I_hi + hospA0 mu omega g0 gh beta) -
          (hospA2 mu omega g0 b beta * I_lo * I_lo + hospA1 mu omega g0 gh b beta * I_lo + hospA0 mu omega g0 gh beta) := by
        let ev : Nat → K := fun
          | 0 => hospA2 mu omega g0 b beta | 1 => hospA1 mu omega g0 gh b beta
          | 2 => hospA0 mu omega g0 gh beta | 3 => I_lo | 4 => I_hi | _ => 0
        exact poly_eq_of_norm ev
          ((PExpr.var 4 -p PExpr.var 3) *p (PExpr.var 0 *p (PExpr.var 3 +p PExpr.var 4) +p PExpr.var 1))
          ((PExpr.var 0 *p PExpr.var 4 *p PExpr.var 4 +p PExpr.var 1 *p PExpr.var 4 +p PExpr.var 2) -p
           (PExpr.var 0 *p PExpr.var 3 *p PExpr.var 3 +p PExpr.var 1 *p PExpr.var 3 +p PExpr.var 2)) rfl
      rw [hid, heq_hi, heq_lo, sub_self']
    rcases mul_eq_zero_iff'.mp hdiff with h0 | hlin
    · exact False.elim (ne_of_gt' (sub_pos_of_lt' hlt) h0)
    · have h3 := congrArg (fun z => z + -(hospA2 mu omega g0 b beta * (I_lo + I_hi))) hlin
      rw [zero_add', add_comm' (hospA2 mu omega g0 b beta * (I_lo + I_hi)), add_assoc', add_neg_cancel', add_zero'] at h3
      exact h3
  rw [hospital_jacobian_det_eq_poly_deriv mu omega g0 gh b beta I_lo (ne_of_gt' h1lo) heq_lo,
      hospital_jacobian_det_eq_poly_deriv mu omega g0 gh b beta I_hi (ne_of_gt' h1hi) heq_hi, ha1_eq]
  have hd_lo : (1 + 1) * hospA2 mu omega g0 b beta * I_lo + -(hospA2 mu omega g0 b beta * (I_lo + I_hi)) =
      -(hospA2 mu omega g0 b beta * (I_hi - I_lo)) := by
    have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
    let ev : Nat → K := fun | 0 => hospA2 mu omega g0 b beta | 1 => I_lo | 2 => I_hi | _ => 0
    have h := poly_eq_of_norm ev
      ((PExpr.const 1 +p PExpr.const 1) *p PExpr.var 0 *p PExpr.var 1 +p PExpr.neg (PExpr.var 0 *p (PExpr.var 1 +p PExpr.var 2)))
      (PExpr.neg (PExpr.var 0 *p (PExpr.var 2 -p PExpr.var 1))) rfl
    simpa [evalPExpr, ev, h1'] using h
  have hd_hi : (1 + 1) * hospA2 mu omega g0 b beta * I_hi + -(hospA2 mu omega g0 b beta * (I_lo + I_hi)) =
      hospA2 mu omega g0 b beta * (I_hi - I_lo) := by
    have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
    let ev : Nat → K := fun | 0 => hospA2 mu omega g0 b beta | 1 => I_lo | 2 => I_hi | _ => 0
    have h := poly_eq_of_norm ev
      ((PExpr.const 1 +p PExpr.const 1) *p PExpr.var 0 *p PExpr.var 2 +p PExpr.neg (PExpr.var 0 *p (PExpr.var 1 +p PExpr.var 2)))
      (PExpr.var 0 *p (PExpr.var 2 -p PExpr.var 1)) rfl
    simpa [evalPExpr, ev, h1'] using h
  rw [hd_lo, hd_hi]
  constructor
  · have hmul := mul_lt_mul_of_pos_left' (div_pos' hlo h1lo) (neg_lt_zero_of_pos' (mul_pos' ha2_pos (sub_pos_of_lt' hlt)))
    rw [mul_zero'] at hmul; exact hmul
  · exact mul_pos' (div_pos' hhi h1hi) (mul_pos' ha2_pos (sub_pos_of_lt' hlt))

/-- Theorem C3: Supercritical endemic equilibrium always has strictly positive Jacobian determinant. -/
theorem hospital_supercritical_det_pos (mu omega g0 gh b beta I : K)
    (hmu : 0 < mu) (homega : 0 ≤ omega) (hg0 : 0 ≤ g0) (hgh : 0 < gh)
    (hb : 0 ≤ b) (hR0 : 1 < hospitalR0 beta mu g0 gh) (hI : 0 < I)
    (heq : hospitalPoly mu omega g0 gh b beta I = 0) :
    0 < hospJacDet mu omega g0 gh b beta I := by
  have hmo : 0 < mu + omega := add_pos_of_pos_of_nonneg' hmu homega
  have hdfull : 0 < mu + g0 + gh := add_pos' (add_pos_of_pos_of_nonneg' hmu hg0) hgh
  have hbeta_gt : mu + g0 + gh < beta := by
    unfold hospitalR0 at hR0
    rw [lt_div_iff_of_pos' hdfull, one_mul'] at hR0; exact hR0
  have hbeta_pos : 0 < beta := OrderedField.lt_trans 0 _ beta hdfull hbeta_gt
  have h1bI : 0 < 1 + b * I := add_pos_of_pos_of_nonneg' zero_lt_one' (mul_nonneg' hb (le_of_lt' hI))
  have ha0_neg : hospA0 mu omega g0 gh beta < 0 := by
    unfold hospA0
    have hneg : mu + g0 + gh - beta < 0 := by
      have heq' : mu + g0 + gh - beta = -(beta - (mu + g0 + gh)) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, neg_add', neg_neg', add_comm']
      rw [heq']; exact neg_lt_zero_of_pos' (sub_pos_of_lt' hbeta_gt)
    have hmul := mul_lt_mul_of_pos_left' hmo hneg
    rw [mul_zero'] at hmul; exact hmul
  have ha2_nn : 0 ≤ hospA2 mu omega g0 b beta := by
    unfold hospA2
    exact mul_nonneg' (mul_nonneg' (le_of_lt' hbeta_pos) hb) (le_of_lt' (add_pos_of_pos_of_nonneg' hmo hg0))
  rw [hospital_jacobian_det_eq_poly_deriv mu omega g0 gh b beta I (ne_of_gt' h1bI) heq]
  have hderiv_pos : 0 < (1 + 1) * hospA2 mu omega g0 b beta * I + hospA1 mu omega g0 gh b beta := by
    rw [hospital_poly_quadratic_expansion] at heq
    have hmul_I : I * ((1 + 1) * hospA2 mu omega g0 b beta * I + hospA1 mu omega g0 gh b beta) =
        hospA2 mu omega g0 b beta * I * I + (- hospA0 mu omega g0 gh beta) := by
      have hid :
          I * ((1 + 1) * hospA2 mu omega g0 b beta * I + hospA1 mu omega g0 gh b beta) -
          (hospA2 mu omega g0 b beta * I * I + (- hospA0 mu omega g0 gh beta)) =
          hospA2 mu omega g0 b beta * I * I + hospA1 mu omega g0 gh b beta * I + hospA0 mu omega g0 gh beta := by
        have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
        let ev : Nat → K := fun
          | 0 => hospA2 mu omega g0 b beta | 1 => hospA1 mu omega g0 gh b beta
          | 2 => hospA0 mu omega g0 gh beta | 3 => I | _ => 0
        have h := poly_eq_of_norm ev
          (PExpr.var 3 *p ((PExpr.const 1 +p PExpr.const 1) *p PExpr.var 0 *p PExpr.var 3 +p PExpr.var 1) -p
           (PExpr.var 0 *p PExpr.var 3 *p PExpr.var 3 +p PExpr.neg (PExpr.var 2)))
          (PExpr.var 0 *p PExpr.var 3 *p PExpr.var 3 +p PExpr.var 1 *p PExpr.var 3 +p PExpr.var 2) rfl
        simpa [evalPExpr, ev, h1'] using h
      rw [heq] at hid
      have h3 := congrArg (fun z => z + (hospA2 mu omega g0 b beta * I * I + (- hospA0 mu omega g0 gh beta))) hid
      rw [zero_add', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero'] at h3
      exact h3
    have hprod_pos : 0 < I * ((1 + 1) * hospA2 mu omega g0 b beta * I + hospA1 mu omega g0 gh b beta) := by
      rw [hmul_I]
      exact add_pos_of_nonneg_of_pos' (mul_nonneg' (mul_nonneg' ha2_nn (le_of_lt' hI)) (le_of_lt' hI))
        (neg_pos_of_neg' ha0_neg)
    have hinv := inv_pos' hI
    have h2 := mul_lt_mul_of_pos_left' hinv hprod_pos
    rw [mul_zero', ← mul_assoc', inv_mul_cancel' (ne_of_gt' hI), one_mul'] at h2
    exact h2
  exact mul_pos' (div_pos' hI h1bI) hderiv_pos

/-- Theorem C4 (AM–GM Saturation Trace Ceiling):
    `I · (b γ_h / (1 + b I)^2) ≤ γ_h / 4` for all `I > 0, b ≥ 0, γ_h > 0`,
    with equality iff `b I = 1` (for `b > 0`). -/
theorem hospital_trace_amgm_upper_bound (gh b I : K)
    (hgh : 0 < gh) (hb : 0 ≤ b) (hI : 0 < I) :
    I * (b * gh / ((1 + b * I) * (1 + b * I))) ≤ gh / ofIntK 4 ∧
    (0 < b → (I * (b * gh / ((1 + b * I) * (1 + b * I))) = gh / ofIntK 4 ↔ b * I = 1)) := by
  have h1bI : 0 < 1 + b * I := add_pos_of_pos_of_nonneg' zero_lt_one' (mul_nonneg' hb (le_of_lt' hI))
  have hsq : 0 < (1 + b * I) * (1 + b * I) := mul_pos' h1bI h1bI
  have h4pos : (0 : K) < ofIntK 4 := by
    rw [ofIntK_four]; exact add_pos' (add_pos' zero_lt_one' zero_lt_one') (add_pos' zero_lt_one' zero_lt_one')
  have hmul_div : I * (b * gh / ((1 + b * I) * (1 + b * I))) =
      (I * (b * gh)) / ((1 + b * I) * (1 + b * I)) := by
    change I * ((b * gh) * OrderedField.inv _) = (I * (b * gh)) * OrderedField.inv _
    rw [← mul_assoc']
  have hgap :
      gh * ((1 + b * I) * (1 + b * I)) - (I * (b * gh)) * ofIntK 4 =
      gh * ((1 - b * I) * (1 - b * I)) := by
    rw [ofIntK_four]
    have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
    let ev : Nat → K := fun | 0 => gh | 1 => b | 2 => I | _ => 0
    have h := poly_eq_of_norm ev
      (PExpr.var 0 *p ((PExpr.const 1 +p PExpr.var 1 *p PExpr.var 2) *p (PExpr.const 1 +p PExpr.var 1 *p PExpr.var 2)) -p
       (PExpr.var 2 *p (PExpr.var 1 *p PExpr.var 0)) *p ((PExpr.const 1 +p PExpr.const 1) +p (PExpr.const 1 +p PExpr.const 1)))
      (PExpr.var 0 *p ((PExpr.const 1 -p PExpr.var 1 *p PExpr.var 2) *p (PExpr.const 1 -p PExpr.var 1 *p PExpr.var 2))) rfl
    simpa [evalPExpr, ev, h1'] using h
  rw [hmul_div]
  constructor
  · rw [div_le_div_iff' hsq h4pos]
    apply le_of_sub_nonneg'
    rw [hgap]
    exact mul_nonneg' (le_of_lt' hgh) (sq_nonneg' _)
  · intro _hbpos
    rw [div_eq_div_iff' (ne_of_gt' hsq) (ne_of_gt' h4pos)]
    constructor
    · intro h
      have h0 : gh * ((1 + b * I) * (1 + b * I)) - (I * (b * gh)) * ofIntK 4 = 0 := by
        rw [h, sub_self']
      rw [hgap] at h0
      rcases mul_eq_zero_iff'.mp h0 with hg0' | hsq0
      · exact False.elim (ne_of_gt' hgh hg0')
      · have hlin : 1 - b * I = 0 := by
          rcases mul_eq_zero_iff'.mp hsq0 with h' | h' <;> exact h'
        have h3 := congrArg (fun z => z + b * I) hlin
        rw [zero_add', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero'] at h3
        exact h3.symm
    · intro heq
      have hlin : 1 - b * I = 0 := by rw [heq, sub_self']
      have h0 : gh * ((1 + b * I) * (1 + b * I)) - (I * (b * gh)) * ofIntK 4 = 0 := by
        rw [hgap, hlin, mul_zero', mul_zero']
      have h3 := congrArg (fun z => z + (I * (b * gh)) * ofIntK 4) h0
      rw [zero_add', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero'] at h3
      exact h3.symm

/-- Theorem C5 (Universal No-Hopf-Oscillation Theorem — Independent of `b` and `β`!):
    whenever `γ_h ≤ 4 (μ + ω)`, the planar Jacobian trace is STRICTLY NEGATIVE (`tr(J) < 0`)
    at EVERY endemic equilibrium `I > 0`, for EVERY hospital saturation `b ≥ 0` and `β > 0`. -/
theorem universal_no_hopf_oscillation_criterion (mu omega gh b beta I : K)
    (_hmu : 0 < mu) (_homega : 0 ≤ omega) (hgh : 0 < gh)
    (hb : 0 ≤ b) (hbeta : 0 < beta) (hI : 0 < I)
    (hbound : gh ≤ ofIntK 4 * (mu + omega)) :
    hospJacTrace mu omega gh b beta I < 0 := by
  have h4pos : (0 : K) < ofIntK 4 := by
    rw [ofIntK_four]; exact add_pos' (add_pos' zero_lt_one' zero_lt_one') (add_pos' zero_lt_one' zero_lt_one')
  have ⟨hamgm, _⟩ := hospital_trace_amgm_upper_bound gh b I hgh hb hI
  have hgh4_le : gh / ofIntK 4 ≤ mu + omega := by
    rw [div_le_iff_of_pos' h4pos, mul_comm' (mu + omega)]; exact hbound
  have hterm_le : I * (b * gh / ((1 + b * I) * (1 + b * I))) ≤ mu + omega := le_trans' hamgm hgh4_le
  unfold hospJacTrace hospJac11 hospJac22
  rw [mul_sub']
  have h1 : I * (b * gh / ((1 + b * I) * (1 + b * I))) - I * beta + -(mu + omega) =
      (I * (b * gh / ((1 + b * I) * (1 + b * I))) - (mu + omega)) - I * beta := by
    let ev : Nat → K := fun
      | 0 => I * (b * gh / ((1 + b * I) * (1 + b * I))) | 1 => I * beta | 2 => mu + omega | _ => 0
    exact poly_eq_of_norm ev
      ((PExpr.var 0 -p PExpr.var 1) +p PExpr.neg (PExpr.var 2))
      ((PExpr.var 0 -p PExpr.var 2) -p PExpr.var 1) rfl
  rw [h1]
  have hfirst_np : I * (b * gh / ((1 + b * I) * (1 + b * I))) - (mu + omega) ≤ 0 :=
    sub_nonpos_of_le' hterm_le
  have h2 := add_lt_add_left' (I * (b * gh / ((1 + b * I) * (1 + b * I))) - (mu + omega))
    (neg_lt_zero_of_pos' (mul_pos' hI hbeta))
  rw [add_zero', ← sub_eq_add_neg] at h2
  exact lt_of_lt_of_le' h2 hfirst_np

/-- Theorem C6 (Necessary Condition for Hospital-Saturation Hopf Instability):
    if `0 ≤ tr(J(I))` at `I > 0, β > 0, b ≥ 0`, then strictly `4(μ + ω) < γ_h` and `4(μ + ω + β I) ≤ γ_h`. -/
theorem hopf_instability_necessary_condition (mu omega gh b beta I : K)
    (_hmu : 0 < mu) (_homega : 0 ≤ omega) (hgh : 0 < gh)
    (hb : 0 ≤ b) (hbeta : 0 < beta) (hI : 0 < I)
    (hhopf : 0 ≤ hospJacTrace mu omega gh b beta I) :
    ofIntK 4 * (mu + omega) < gh ∧ ofIntK 4 * (mu + omega + beta * I) ≤ gh := by
  have h4pos : (0 : K) < ofIntK 4 := by
    rw [ofIntK_four]; exact add_pos' (add_pos' zero_lt_one' zero_lt_one') (add_pos' zero_lt_one' zero_lt_one')
  have ⟨hamgm, _⟩ := hospital_trace_amgm_upper_bound gh b I hgh hb hI
  unfold hospJacTrace hospJac11 hospJac22 at hhopf
  rw [mul_sub'] at hhopf
  have hrearr : mu + omega + beta * I ≤ I * (b * gh / ((1 + b * I) * (1 + b * I))) := by
    apply le_of_sub_nonneg'
    have hid :
        I * (b * gh / ((1 + b * I) * (1 + b * I))) - (mu + omega + beta * I) =
        I * (b * gh / ((1 + b * I) * (1 + b * I))) - I * beta + -(mu + omega) := by
      let ev : Nat → K := fun
        | 0 => I * (b * gh / ((1 + b * I) * (1 + b * I))) | 1 => mu + omega | 2 => beta | 3 => I | _ => 0
      exact poly_eq_of_norm ev
        (PExpr.var 0 -p (PExpr.var 1 +p PExpr.var 2 *p PExpr.var 3))
        ((PExpr.var 0 -p PExpr.var 3 *p PExpr.var 2) +p PExpr.neg (PExpr.var 1)) rfl
    rw [hid]; exact hhopf
  have hle_gh4 : mu + omega + beta * I ≤ gh / ofIntK 4 := le_trans' hrearr hamgm
  have hle_4 : ofIntK 4 * (mu + omega + beta * I) ≤ gh := by
    rw [le_div_iff_of_pos' h4pos, mul_comm'] at hle_gh4; exact hle_gh4
  have hlt_4 : ofIntK 4 * (mu + omega) < ofIntK 4 * (mu + omega + beta * I) := by
    have hlt_in : mu + omega < mu + omega + beta * I := by
      have h := add_lt_add_left' (mu + omega) (mul_pos' hbeta hI)
      rw [add_zero'] at h; exact h
    exact mul_lt_mul_of_pos_left' h4pos hlt_in
  exact ⟨lt_of_lt_of_le' hlt_4 hle_4, hle_4⟩

end OrderedFieldAlgebra

/-! ## Section 7: Concrete Verified Exact-Rational (`RatQ`) Witnesses -/

/-- Witness 1 (Protected Coexistence of an Intrinsically Less-Transmissible Immune-Escape Variant):
    `μ = 1/20, ω = 1/20, γ_1 = γ_2 = 9/10` (`κ = 9/10`), `R_1 = 3, R_2 = 2` (`1 < R_2 < R_1`),
    `σ_{12} = 1/2 > σ_{12}^crit = 5/18, σ_{21} = 0` ⇒ `R_{2|1} = 19/15 > 1` and `R_{1|2} = 3/2 > 1`. -/
theorem witness_immune_escape_coexistence :
    let mu : RatQ := mkQ 1 20 (by decide)
    let omega : RatQ := mkQ 1 20 (by decide)
    let g : RatQ := mkQ 9 10 (by decide)
    let R1 : RatQ := mkQ 3 1 (by decide)
    let R2 : RatQ := mkQ 2 1 (by decide)
    let s12 : RatQ := mkQ 1 2 (by decide)
    let s21 : RatQ := mkQ 0 1 (by decide)
    criticalEscape mu omega g R1 R2 = mkQ 5 18 (by decide) ∧
    criticalEscape mu omega g R1 R2 < s12 ∧
    invasionR mu omega g R1 R2 s12 = mkQ 19 15 (by decide) ∧
    invasionR mu omega g R2 R1 s21 = mkQ 3 2 (by decide) ∧
    mkQ 1 1 (by decide) < invasionR mu omega g R1 R2 s12 ∧
    mkQ 1 1 (by decide) < invasionR mu omega g R2 R1 s21 := by
  dsimp only
  unfold criticalEscape invasionR convalescentFrac
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · change rawLt _ _; unfold rawLt; decide
  · apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · change rawLt _ _; unfold rawLt; decide
  · change rawLt _ _; unfold rawLt; decide

/-- Witness 2 (Asymmetric Strain Replacement):
    `R_1 = 2, R_2 = 3, σ_{12} = 4/5, σ_{21} = 1/10 < σ_{21}^crit = 5/18` ⇒
    `R_{2|1} = 129/50 > 1` and `R_{1|2} = 59/75 < 1`. -/
theorem witness_asymmetric_strain_replacement :
    let mu : RatQ := mkQ 1 20 (by decide)
    let omega : RatQ := mkQ 1 20 (by decide)
    let g : RatQ := mkQ 9 10 (by decide)
    let R1 : RatQ := mkQ 2 1 (by decide)
    let R2 : RatQ := mkQ 3 1 (by decide)
    let s12 : RatQ := mkQ 4 5 (by decide)
    let s21 : RatQ := mkQ 1 10 (by decide)
    criticalEscape mu omega g R2 R1 = mkQ 5 18 (by decide) ∧
    invasionR mu omega g R1 R2 s12 = mkQ 129 50 (by decide) ∧
    invasionR mu omega g R2 R1 s21 = mkQ 59 75 (by decide) ∧
    mkQ 1 1 (by decide) < invasionR mu omega g R1 R2 s12 ∧
    invasionR mu omega g R2 R1 s21 < mkQ 1 1 (by decide) := by
  dsimp only
  unfold criticalEscape invasionR convalescentFrac
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · change rawLt _ _; unfold rawLt; decide
  · change rawLt _ _; unfold rawLt; decide

/-- Witness 3 (Hospital-Saturation Sub-Threshold Backward Bifurcation & Hyperbolic Saddle):
    `μ = 1/20, ω = 3/20, γ_0 = 3/20, γ_h = 4/5, b = 20 > b_crit = 115/16, β = 12/17` (`R_0^hosp = 12/17 < 1`):
    two exact rational roots `I_- = 1/15` (`det J < 0`, saddle) and `I_+ = 5/28` (`det J > 0`) coexist. -/
theorem witness_hospital_backward_bifurcation_saddle :
    let mu : RatQ := mkQ 1 20 (by decide)
    let omega : RatQ := mkQ 3 20 (by decide)
    let g0 : RatQ := mkQ 3 20 (by decide)
    let gh : RatQ := mkQ 4 5 (by decide)
    let b : RatQ := mkQ 20 1 (by decide)
    let beta : RatQ := mkQ 12 17 (by decide)
    let I_lo : RatQ := mkQ 1 15 (by decide)
    let I_hi : RatQ := mkQ 5 28 (by decide)
    hospitalR0 beta mu g0 gh = mkQ 12 17 (by decide) ∧
    criticalHospitalSaturation mu omega g0 gh = mkQ 115 16 (by decide) ∧
    hospitalPoly mu omega g0 gh b beta I_lo = mkQ 0 1 (by decide) ∧
    hospitalPoly mu omega g0 gh b beta I_hi = mkQ 0 1 (by decide) ∧
    hospJacDet mu omega g0 gh b beta I_lo < mkQ 0 1 (by decide) ∧
    mkQ 0 1 (by decide) < hospJacDet mu omega g0 gh b beta I_hi := by
  dsimp only
  unfold hospitalR0 criticalHospitalSaturation hospitalPoly hospJacDet hospJac11 hospJac12 hospJac21 hospJac22
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · change rawLt _ _; unfold rawLt; decide
  · change rawLt _ _; unfold rawLt; decide

/-- Witness 4 (Hospital-Saturation Hopf Unstable Focus Driving Periodic Epidemic Limit Cycles):
    `μ = 1/20, ω = 1/20, γ_0 = 1/5, γ_h = 4, b = 30, β = 25/4` (`R_0^hosp = 25/17 > 1`), `I^* = 1/50`:
    `P_hosp(1/50) = 0`, `tr(J) = 57/80 > 0`, and `det(J) = 89/640 > 0`. -/
theorem witness_hospital_hopf_unstable_focus :
    let mu : RatQ := mkQ 1 20 (by decide)
    let omega : RatQ := mkQ 1 20 (by decide)
    let g0 : RatQ := mkQ 1 5 (by decide)
    let gh : RatQ := mkQ 4 1 (by decide)
    let b : RatQ := mkQ 30 1 (by decide)
    let beta : RatQ := mkQ 25 4 (by decide)
    let Istar : RatQ := mkQ 1 50 (by decide)
    hospitalR0 beta mu g0 gh = mkQ 25 17 (by decide) ∧
    hospitalPoly mu omega g0 gh b beta Istar = mkQ 0 1 (by decide) ∧
    hospJacTrace mu omega gh b beta Istar = mkQ 57 80 (by decide) ∧
    hospJacDet mu omega g0 gh b beta Istar = mkQ 89 640 (by decide) ∧
    mkQ 0 1 (by decide) < hospJacTrace mu omega gh b beta Istar ∧
    mkQ 0 1 (by decide) < hospJacDet mu omega g0 gh b beta Istar := by
  dsimp only
  unfold hospitalR0 hospitalPoly hospJacTrace hospJacDet hospJac11 hospJac12 hospJac21 hospJac22
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · change rawLt _ _; unfold rawLt; decide
  · change rawLt _ _; unfold rawLt; decide

/-- Witness 5 (Universal No-Hopf Boundary):
    `μ = 1/20, ω = 3/20, γ_h = 4/5` satisfies `γ_h = 4 (μ + ω)`,
    certifying `tr(J) < 0` across all `b ≥ 0, β > 0, I > 0` by Theorem C5. -/
theorem witness_universal_no_hopf_regime :
    let mu : RatQ := mkQ 1 20 (by decide)
    let omega : RatQ := mkQ 3 20 (by decide)
    let gh : RatQ := mkQ 4 5 (by decide)
    gh = ofIntK 4 * (mu + omega) := by
  dsimp only
  rw [ofIntK_four]
  apply Quotient.sound; change ratEq _ _; unfold ratEq; decide

end ImmuneEscapeHospitalSaturation
