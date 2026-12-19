/-
  Pure Init-only Lean 4 formalization of core algebraic and combinatorial
  mechanisms for:
    "Resolution of the Puthenpurakal, Watanabe, and Yoshida Conjecture
     on the Strong Rees Property"

  All theorems are proved constructively in Lean 4 Init with zero external
  dependencies and zero Classical.choice (axioms strictly <= {propext, Quot.sound}).
-/

namespace StrongRees

-- ============================================================================
-- 1. Abstract Ideal Poset & Strong Rees Property (SRP)
-- ============================================================================

/-- Strong Rees Property on an abstract ideal poset (I, le, mu):
    every strict upper bound J > I has strictly smaller generator count mu J < mu I. -/
def HasSRP {α : Type} (le : α → α → Prop) (mu : α → Nat) (I : α) : Prop :=
  ∀ J, le I J → I ≠ J → mu J < mu I

/-- Theorem 1 (Strict Monotonicity of mu(m^n) under SRP):
    If every power m^n (n >= 1) satisfies SRP and m^n > m^(n+1), then
    mu(m^a) < mu(m^b) whenever 1 <= a < b. -/
theorem srp_powers_strict_mono {α : Type} (le : α → α → Prop) (mu : α → Nat)
    (pow : Nat → α)
    (h_step_le : ∀ n, 1 ≤ n → le (pow (n + 1)) (pow n))
    (h_step_ne : ∀ n, 1 ≤ n → pow (n + 1) ≠ pow n)
    (h_srp : ∀ n, 1 ≤ n → HasSRP le mu (pow n)) :
    ∀ a b, 1 ≤ a → a < b → mu (pow a) < mu (pow b) := by
  intro a b ha hab
  induction b with
  | zero => omega
  | succ k ih =>
    have h_last : mu (pow k) < mu (pow (k + 1)) := by
      have hk : 1 ≤ k := by omega
      exact h_srp (k + 1) (by omega) (pow k) (h_step_le k hk) (h_step_ne k hk)
    if h_eq : a = k then
      rw [h_eq]; exact h_last
    else
      have hak : a < k := by omega
      have h1 := ih hak
      omega

/-- Theorem 2 (Exact Sufficient Criterion, Theorem 1.2):
    If mu(pow n) = e * n + 1 (e >= 1), every ideal I has an order ord I >= 1
    with I <= pow (ord I) and mu I <= e * (ord I) + 1, and every J > pow n
    either has mu J = 1 (the unit ideal) or ord J < n, then the ideals having
    SRP are EXACTLY { pow n | n >= 1 }. -/
theorem sufficient_criterion_star {α : Type} [DecidableEq α] (le : α → α → Prop) (mu : α → Nat)
    (pow : Nat → α) (ord : α → Nat) (e : Nat)
    (he : 1 ≤ e)
    (h_mu_pow : ∀ n, 1 ≤ n → mu (pow n) = e * n + 1)
    (h_le_pow : ∀ I, 1 ≤ ord I → le I (pow (ord I)))
    (h_mu_bound : ∀ I, 1 ≤ ord I → mu I ≤ e * ord I + 1)
    (h_strict_ord : ∀ n J, 1 ≤ n → le (pow n) J → pow n ≠ J →
      (mu J = 1) ∨ (1 ≤ ord J ∧ ord J < n)) :
    ∀ I, 1 ≤ ord I → (HasSRP le mu I ↔ ∃ n, 1 ≤ n ∧ I = pow n) := by
  intro I hI
  constructor
  · intro h_srp
    refine ⟨ord I, hI, ?_⟩
    if h_eq : I = pow (ord I) then
      exact h_eq
    else
      exfalso
      have h_lt : mu (pow (ord I)) < mu I := h_srp (pow (ord I)) (h_le_pow I hI) h_eq
      have h_eq_mu := h_mu_pow (ord I) hI
      have h_bnd := h_mu_bound I hI
      omega
  · rintro ⟨n, hn, rfl⟩ J hle hne
    have h_mu_n := h_mu_pow n hn
    cases h_strict_ord n J hn hle hne with
    | inl h_unit =>
      rw [h_unit, h_mu_n]
      have : 1 ≤ e * n := Nat.mul_pos (by omega) (by omega)
      omega
    | inr h_ord =>
      rcases h_ord with ⟨hJ1, hJlt⟩
      have h_bnd := h_mu_bound J hJ1
      have h_mul : e * ord J + e ≤ e * n := by
        have h1 : ord J + 1 ≤ n := hJlt
        calc e * ord J + e = e * (ord J + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ e * n := Nat.mul_le_mul_left e h1
      omega

-- ============================================================================
-- 2. Pullback Criterion (Counterexample Family I, Theorem 1.5(a))
-- ============================================================================

/-- Theorem 3 (Exact Pullback SRP Equivalence, Theorem 1.5(a)):
    Given a closure operator ext (representing I -> I*S) on ideals of A such that:
      - I <= ext I for all I,
      - mu_A(I) < mu_A(ext I) whenever I != ext I,
      - mu_A(J) = m * mu_S(J) (m >= 1) on S-ideals (ext J = J),
      - J <= K implies ext J <= ext K (and ext(ext J) = ext J),
    an ideal I has SRP in A iff ext I = I and I has SRP in S. -/
theorem pullback_srp_iff {α : Type} [DecidableEq α] (le : α → α → Prop)
    (muA muS : α → Nat) (ext : α → α) (m : Nat)
    (hm : 1 ≤ m)
    (h_le_ext : ∀ I, le I (ext I))
    (h_ext_mono : ∀ I J, le I J → le (ext I) (ext J))
    (h_ext_idem : ∀ I, ext (ext I) = ext I)
    (h_strict_jump : ∀ I, I ≠ ext I → muA I < muA (ext I))
    (h_le_jump : ∀ I, muA I ≤ muA (ext I))
    (h_scale : ∀ J, ext J = J → muA J = m * muS J)
    (h_le_antisym : ∀ I J, le I J → le J I → I = J) :
    ∀ I, HasSRP le muA I ↔
      (ext I = I ∧ ∀ J, ext J = J → le I J → I ≠ J → muS J < muS I) := by
  intro I
  constructor
  · intro h_srpA
    have h_fixed : ext I = I := by
      if h : I = ext I then
        exact h.symm
      else
        exfalso
        have h1 := h_srpA (ext I) (h_le_ext I) h
        have h2 := h_strict_jump I h
        exact Nat.lt_asymm h1 h2
    refine ⟨h_fixed, ?_⟩
    intro J hJ hle hne
    have hlt := h_srpA J hle hne
    rw [h_scale J hJ, h_scale I h_fixed] at hlt
    if hba : muS I ≤ muS J then
      exfalso
      have hmul : m * muS I ≤ m * muS J := Nat.mul_le_mul_left m hba
      exact Nat.not_lt_of_ge hmul hlt
    else
      exact Nat.gt_of_not_le hba
  · rintro ⟨h_fixed, h_srpS⟩ J hle hne
    have h_le_extJ : le I (ext J) := by
      have h1 := h_ext_mono I J hle
      rw [h_fixed] at h1
      exact h1
    have h_ne_extJ : I ≠ ext J := by
      intro h_eq
      have h_leJI : le J I := by
        rw [h_eq]
        exact h_le_ext J
      exact hne (h_le_antisym I J hle h_leJI)
    have h_muS_lt : muS (ext J) < muS I :=
      h_srpS (ext J) (h_ext_idem J) h_le_extJ h_ne_extJ
    have h_muA_extJ : muA (ext J) = m * muS (ext J) := h_scale (ext J) (h_ext_idem J)
    have h_muA_I : muA I = m * muS I := h_scale I h_fixed
    have h_mul_lt : m * muS (ext J) < m * muS I := Nat.mul_lt_mul_of_pos_left h_muS_lt hm
    have h_j_le := h_le_jump J
    rw [h_muA_extJ] at h_j_le
    rw [h_muA_I]
    exact Nat.lt_of_le_of_lt h_j_le h_mul_lt

-- ============================================================================
-- 3. Characteristic-Free Commutative Ring Identities (Theorem 1.4 & Fam III)
-- ============================================================================

/-- Minimal constructive commutative ring class (no Mathlib, arbitrary char). -/
class CommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

section RingIdentities
variable {R : Type} [CommRing R]

def rzero : R := CommRing.zero
def rone : R := CommRing.one
def radd (a b : R) : R := CommRing.add a b
def rneg (a : R) : R := CommRing.neg a
def rmul (a b : R) : R := CommRing.mul a b
def rsub (a b : R) : R := radd a (rneg b)

local infixl:65 " +ᵣ " => radd
local prefix:75 "-ᵣ" => rneg
local infixl:70 " *ᵣ " => rmul
local infixl:65 " -ᵣ " => rsub

def rpow (a : R) : Nat → R
  | 0 => rone
  | n + 1 => a *ᵣ rpow a n

theorem r_add_assoc (a b c : R) : (a +ᵣ b) +ᵣ c = a +ᵣ (b +ᵣ c) := CommRing.add_assoc a b c
theorem r_add_comm (a b : R) : a +ᵣ b = b +ᵣ a := CommRing.add_comm a b
theorem r_zero_add (a : R) : rzero +ᵣ a = a := CommRing.zero_add a
theorem r_add_left_neg (a : R) : (-ᵣa) +ᵣ a = rzero := CommRing.add_left_neg a
theorem r_mul_assoc (a b c : R) : (a *ᵣ b) *ᵣ c = a *ᵣ (b *ᵣ c) := CommRing.mul_assoc a b c
theorem r_mul_comm (a b : R) : a *ᵣ b = b *ᵣ a := CommRing.mul_comm a b
theorem r_one_mul (a : R) : rone *ᵣ a = a := CommRing.one_mul a
theorem r_left_distrib (a b c : R) : a *ᵣ (b +ᵣ c) = a *ᵣ b +ᵣ a *ᵣ c := CommRing.left_distrib a b c

theorem add_zero_r (a : R) : a +ᵣ rzero = a := by
  rw [r_add_comm, r_zero_add]

theorem add_right_neg_r (a : R) : a +ᵣ (-ᵣa) = rzero := by
  rw [r_add_comm, r_add_left_neg]

theorem mul_one_r (a : R) : a *ᵣ rone = a := by
  rw [r_mul_comm, r_one_mul]

theorem right_distrib_r (a b c : R) : (a +ᵣ b) *ᵣ c = a *ᵣ c +ᵣ b *ᵣ c := by
  rw [r_mul_comm, r_left_distrib, r_mul_comm c a, r_mul_comm c b]

theorem mul_zero_r (a : R) : a *ᵣ rzero = rzero := by
  have h1 : a *ᵣ rzero +ᵣ a *ᵣ rzero = a *ᵣ rzero := by
    rw [← r_left_distrib, r_zero_add]
  have h2 : (-ᵣ(a *ᵣ rzero)) +ᵣ (a *ᵣ rzero +ᵣ a *ᵣ rzero) = (-ᵣ(a *ᵣ rzero)) +ᵣ (a *ᵣ rzero) :=
    congrArg (fun z => (-ᵣ(a *ᵣ rzero)) +ᵣ z) h1
  rw [← r_add_assoc, r_add_left_neg, r_zero_add] at h2
  exact h2

theorem mul_neg_r (a b : R) : a *ᵣ (-ᵣb) = -ᵣ(a *ᵣ b) := by
  have h1 : a *ᵣ b +ᵣ a *ᵣ (-ᵣb) = rzero := by
    rw [← r_left_distrib, add_right_neg_r, mul_zero_r]
  have h2 : (-ᵣ(a *ᵣ b)) +ᵣ (a *ᵣ b +ᵣ a *ᵣ (-ᵣb)) = (-ᵣ(a *ᵣ b)) +ᵣ rzero :=
    congrArg (fun z => (-ᵣ(a *ᵣ b)) +ᵣ z) h1
  rw [← r_add_assoc, r_add_left_neg, r_zero_add, add_zero_r] at h2
  exact h2

theorem neg_mul_r (a b : R) : (-ᵣa) *ᵣ b = -ᵣ(a *ᵣ b) := by
  rw [r_mul_comm, mul_neg_r, r_mul_comm]

theorem neg_add_r (a b : R) : -ᵣ(a +ᵣ b) = (-ᵣa) +ᵣ (-ᵣb) := by
  have h1 : (a +ᵣ b) +ᵣ ((-ᵣa) +ᵣ (-ᵣb)) = rzero := by
    calc (a +ᵣ b) +ᵣ ((-ᵣa) +ᵣ (-ᵣb))
        = (a +ᵣ (-ᵣa)) +ᵣ (b +ᵣ (-ᵣb)) := by
          rw [r_add_assoc, ← r_add_assoc b, r_add_comm b (-ᵣa),
              r_add_assoc (-ᵣa), ← r_add_assoc]
      _ = rzero +ᵣ rzero := by rw [add_right_neg_r, add_right_neg_r]
      _ = rzero := r_zero_add rzero
  have h2 : (-ᵣ(a +ᵣ b)) +ᵣ ((a +ᵣ b) +ᵣ ((-ᵣa) +ᵣ (-ᵣb))) = (-ᵣ(a +ᵣ b)) +ᵣ rzero :=
    congrArg (fun z => (-ᵣ(a +ᵣ b)) +ᵣ z) h1
  rw [← r_add_assoc, r_add_left_neg, r_zero_add, add_zero_r] at h2
  exact h2.symm

theorem neg_neg_r (a : R) : -ᵣ(-ᵣa) = a := by
  have h1 : (-ᵣa) +ᵣ a = rzero := r_add_left_neg a
  have h2 : (-ᵣ(-ᵣa)) +ᵣ ((-ᵣa) +ᵣ a) = (-ᵣ(-ᵣa)) +ᵣ rzero :=
    congrArg (fun z => (-ᵣ(-ᵣa)) +ᵣ z) h1
  rw [← r_add_assoc, r_add_left_neg, r_zero_add, add_zero_r] at h2
  exact h2.symm

theorem sub_self_r (a : R) : a -ᵣ a = rzero := add_right_neg_r a

theorem mul_sub_r (a b c : R) : a *ᵣ (b -ᵣ c) = a *ᵣ b -ᵣ a *ᵣ c := by
  simp only [rsub, r_left_distrib, mul_neg_r]

theorem sub_mul_r (a b c : R) : (a -ᵣ b) *ᵣ c = a *ᵣ c -ᵣ b *ᵣ c := by
  simp only [rsub, right_distrib_r, neg_mul_r]

theorem rpow_add (a : R) (m n : Nat) : rpow a (m + n) = rpow a m *ᵣ rpow a n := by
  induction m with
  | zero => simp only [Nat.zero_add, rpow, r_one_mul]
  | succ k ih =>
    have h_eq : k + 1 + n = (k + n) + 1 := by omega
    rw [h_eq, rpow, ih, rpow, r_mul_assoc]

/-- Helper cancellation of 3 paired opposite terms:
    (A - B) + (B - C) + (C - A) = 0 in any CommRing. -/
theorem three_pair_cancel (A B C : R) :
    (A -ᵣ B) +ᵣ (B -ᵣ C) +ᵣ (C -ᵣ A) = rzero := by
  simp only [rsub]
  calc (A +ᵣ -ᵣB) +ᵣ (B +ᵣ -ᵣC) +ᵣ (C +ᵣ -ᵣA)
      = (A +ᵣ ((-ᵣB +ᵣ B) +ᵣ -ᵣC)) +ᵣ (C +ᵣ -ᵣA) := by
        rw [r_add_assoc A (-ᵣB) (B +ᵣ -ᵣC), ← r_add_assoc (-ᵣB) B (-ᵣC)]
    _ = ((A +ᵣ ((-ᵣB +ᵣ B) +ᵣ -ᵣC)) +ᵣ C) +ᵣ (-ᵣA) := by
        rw [← r_add_assoc]
    _ = (A +ᵣ (((-ᵣB +ᵣ B) +ᵣ -ᵣC) +ᵣ C)) +ᵣ (-ᵣA) := by
        rw [r_add_assoc A ((-ᵣB +ᵣ B) +ᵣ -ᵣC) C]
    _ = (A +ᵣ ((-ᵣB +ᵣ B) +ᵣ (-ᵣC +ᵣ C))) +ᵣ (-ᵣA) := by
        rw [r_add_assoc (-ᵣB +ᵣ B) (-ᵣC) C]
    _ = (A +ᵣ (rzero +ᵣ rzero)) +ᵣ (-ᵣA) := by rw [r_add_left_neg, r_add_left_neg]
    _ = A +ᵣ (-ᵣA) := by rw [r_zero_add, add_zero_r]
    _ = rzero := add_right_neg_r A

/-- Theorem 4a (Exact Plucker / Buchsbaum-Rim Syzygy S1, Theorem 1.4):
    For any 2x3 matrix [[a_i, a_j, a_l], [b_i, b_j, b_l]] over ANY CommRing,
    letting r(x,y) = a_x b_y - b_x a_y:
      a_l * r(i,j) - a_j * r(i,l) + a_i * r(j,l) = 0. -/
theorem veronese_plucker_syzygy_S1 (ai aj al bi bj bl : R) :
    al *ᵣ (ai *ᵣ bj -ᵣ bi *ᵣ aj)
      -ᵣ aj *ᵣ (ai *ᵣ bl -ᵣ bi *ᵣ al)
      +ᵣ ai *ᵣ (aj *ᵣ bl -ᵣ bj *ᵣ al) = rzero := by
  rw [mul_sub_r, mul_sub_r, mul_sub_r]
  have h1 : al *ᵣ (ai *ᵣ bj) = ai *ᵣ (bj *ᵣ al) := by
    calc al *ᵣ (ai *ᵣ bj)
        = (ai *ᵣ bj) *ᵣ al := r_mul_comm al (ai *ᵣ bj)
      _ = ai *ᵣ (bj *ᵣ al) := r_mul_assoc ai bj al
  have h2 : al *ᵣ (bi *ᵣ aj) = aj *ᵣ (bi *ᵣ al) := by
    rw [← r_mul_assoc, ← r_mul_assoc, r_mul_comm al bi,
        r_mul_assoc, r_mul_comm al aj, ← r_mul_assoc,
        r_mul_comm bi aj, r_mul_assoc, r_mul_comm bi al]
  have h3 : aj *ᵣ (ai *ᵣ bl) = ai *ᵣ (aj *ᵣ bl) := by
    rw [← r_mul_assoc, ← r_mul_assoc, r_mul_comm aj ai]
  have hneg : -ᵣ(aj *ᵣ (ai *ᵣ bl) -ᵣ aj *ᵣ (bi *ᵣ al)) = aj *ᵣ (bi *ᵣ al) -ᵣ aj *ᵣ (ai *ᵣ bl) := by
    simp only [rsub, neg_add_r, neg_neg_r, r_add_comm]
  rw [rsub, hneg, ← h1, ← h2, ← h3]
  exact three_pair_cancel (al *ᵣ (ai *ᵣ bj)) (al *ᵣ (bi *ᵣ aj)) (aj *ᵣ (ai *ᵣ bl))

/-- Theorem 4b (Exact Linearization Identity for Veronese Lifting, Theorem 1.4):
    Whenever X * p_i' = Y * p_i and X * p_j' = Y * p_j in ANY CommRing:
      X * (p_i * u_j' + p_j' * u_i - p_i' * u_j - p_j * u_i')
        = p_j * (Y * u_i - X * u_i') - p_i * (Y * u_j - X * u_j'). -/
theorem veronese_lifting_identity (X Y pi pi' pj pj' ui ui' uj uj' : R)
    (hi : X *ᵣ pi' = Y *ᵣ pi) (hj : X *ᵣ pj' = Y *ᵣ pj) :
    X *ᵣ ((pi *ᵣ uj' +ᵣ pj' *ᵣ ui) -ᵣ (pi' *ᵣ uj +ᵣ pj *ᵣ ui'))
      = pj *ᵣ (Y *ᵣ ui -ᵣ X *ᵣ ui') -ᵣ pi *ᵣ (Y *ᵣ uj -ᵣ X *ᵣ uj') := by
  rw [mul_sub_r, r_left_distrib, r_left_distrib]
  rw [mul_sub_r, mul_sub_r]
  have t1 : X *ᵣ (pi *ᵣ uj') = pi *ᵣ (X *ᵣ uj') := by
    rw [← r_mul_assoc, r_mul_comm X pi, r_mul_assoc]
  have t2 : X *ᵣ (pj' *ᵣ ui) = pj *ᵣ (Y *ᵣ ui) := by
    rw [← r_mul_assoc, hj, r_mul_comm Y pj, r_mul_assoc]
  have t3 : X *ᵣ (pi' *ᵣ uj) = pi *ᵣ (Y *ᵣ uj) := by
    rw [← r_mul_assoc, hi, r_mul_comm Y pi, r_mul_assoc]
  have t4 : X *ᵣ (pj *ᵣ ui') = pj *ᵣ (X *ᵣ ui') := by
    rw [← r_mul_assoc, r_mul_comm X pj, r_mul_assoc]
  rw [t1, t2, t3, t4]
  simp only [rsub, neg_add_r, neg_neg_r]
  let A := pi *ᵣ (X *ᵣ uj')
  let B := pj *ᵣ (Y *ᵣ ui)
  let C := -ᵣ(pi *ᵣ (Y *ᵣ uj))
  let D := -ᵣ(pj *ᵣ (X *ᵣ ui'))
  show (A +ᵣ B) +ᵣ (C +ᵣ D) = (B +ᵣ D) +ᵣ (C +ᵣ A)
  calc (A +ᵣ B) +ᵣ (C +ᵣ D)
      = (B +ᵣ A) +ᵣ (D +ᵣ C) := by rw [r_add_comm A B, r_add_comm C D]
    _ = B +ᵣ (A +ᵣ (D +ᵣ C)) := r_add_assoc B A (D +ᵣ C)
    _ = B +ᵣ ((D +ᵣ C) +ᵣ A) := by rw [r_add_comm A (D +ᵣ C)]
    _ = B +ᵣ (D +ᵣ (C +ᵣ A)) := by rw [r_add_assoc D C A]
    _ = (B +ᵣ D) +ᵣ (C +ᵣ A) := (r_add_assoc B D (C +ᵣ A)).symm

/-- Weighted telescoping sum: sum_{i=0}^{r-1} X^i Y^(r-1-i) (Y u_i - X u_{i+1}). -/
def telescopeSum (X Y : R) (u : Nat → R) : Nat → R
  | 0 => rzero
  | 1 => Y *ᵣ u 0 -ᵣ X *ᵣ u 1
  | r + 2 =>
    Y *ᵣ telescopeSum X Y u (r + 1)
      +ᵣ rpow X (r + 1) *ᵣ (Y *ᵣ u (r + 1) -ᵣ X *ᵣ u (r + 2))

/-- Theorem 4c (Exact Telescoping Sum Identity, Step B of Theorem 1.4):
    For ALL r >= 1 and ANY sequence u : Nat -> R over ANY CommRing:
      telescopeSum X Y u r = Y^r * u(0) - X^r * u(r). -/
theorem veronese_telescoping_sum (X Y : R) (u : Nat → R) :
    ∀ r, 1 ≤ r → telescopeSum X Y u r = rpow Y r *ᵣ u 0 -ᵣ rpow X r *ᵣ u r := by
  intro r hr
  cases r with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hr)
  | succ k =>
    induction k with
    | zero =>
      simp only [telescopeSum, rpow, mul_one_r]
    | succ m ih =>
      have h_ih := ih (Nat.succ_le_succ (Nat.zero_le m))
      simp only [telescopeSum]
      rw [h_ih]
      rw [mul_sub_r, mul_sub_r]
      have hY : Y *ᵣ (rpow Y (m + 1) *ᵣ u 0) = rpow Y (m + 2) *ᵣ u 0 := by
        rw [← r_mul_assoc]; rfl
      have hX : rpow X (m + 1) *ᵣ (X *ᵣ u (m + 2)) = rpow X (m + 2) *ᵣ u (m + 2) := by
        rw [← r_mul_assoc, r_mul_comm (rpow X (m + 1)) X]; rfl
      have hmid : Y *ᵣ (rpow X (m + 1) *ᵣ u (m + 1)) = rpow X (m + 1) *ᵣ (Y *ᵣ u (m + 1)) := by
        rw [← r_mul_assoc, r_mul_comm Y (rpow X (m + 1)), r_mul_assoc]
      rw [hY, hX, hmid]
      simp only [rsub]
      let A := rpow Y (m + 2) *ᵣ u 0
      let M := rpow X (m + 1) *ᵣ (Y *ᵣ u (m + 1))
      let B := -ᵣ(rpow X (m + 2) *ᵣ u (m + 2))
      show (A +ᵣ (-ᵣM)) +ᵣ (M +ᵣ B) = A +ᵣ B
      calc (A +ᵣ (-ᵣM)) +ᵣ (M +ᵣ B)
          = A +ᵣ ((-ᵣM) +ᵣ (M +ᵣ B)) := r_add_assoc A (-ᵣM) (M +ᵣ B)
        _ = A +ᵣ (((-ᵣM) +ᵣ M) +ᵣ B) := by rw [← r_add_assoc (-ᵣM) M B]
        _ = A +ᵣ (rzero +ᵣ B) := by rw [r_add_left_neg]
        _ = A +ᵣ B := by rw [r_zero_add]

/-- Theorem 5 (Mixed-Characteristic Hankel Minor Vanishing, Counterexample Family III):
    For any u, T in ANY CommRing and any r >= 1, 0 <= i < r, 0 <= j < r,
    setting y(s) = u^(r-s) * T^s makes every 2x2 minor vanish identically:
      y(i) * y(j+1) - y(i+1) * y(j) = 0. -/
theorem mixed_char_hankel_minor_vanishes (u T : R) (r i j : Nat)
    (hi : i < r) (hj : j < r) :
    (rpow u (r - i) *ᵣ rpow T i) *ᵣ (rpow u (r - (j + 1)) *ᵣ rpow T (j + 1))
      -ᵣ (rpow u (r - (i + 1)) *ᵣ rpow T (i + 1)) *ᵣ (rpow u (r - j) *ᵣ rpow T j) = rzero := by
  have rearrange : ∀ a b c d : R, (a *ᵣ b) *ᵣ (c *ᵣ d) = (a *ᵣ c) *ᵣ (b *ᵣ d) := by
    intro a b c d
    calc (a *ᵣ b) *ᵣ (c *ᵣ d)
        = a *ᵣ (b *ᵣ (c *ᵣ d)) := r_mul_assoc a b (c *ᵣ d)
      _ = a *ᵣ ((b *ᵣ c) *ᵣ d) := by rw [← r_mul_assoc b c d]
      _ = a *ᵣ ((c *ᵣ b) *ᵣ d) := by rw [r_mul_comm b c]
      _ = a *ᵣ (c *ᵣ (b *ᵣ d)) := by rw [r_mul_assoc c b d]
      _ = (a *ᵣ c) *ᵣ (b *ᵣ d) := (r_mul_assoc a c (b *ᵣ d)).symm
  rw [rearrange (rpow u (r - i)) (rpow T i) (rpow u (r - (j + 1))) (rpow T (j + 1)),
      rearrange (rpow u (r - (i + 1))) (rpow T (i + 1)) (rpow u (r - j)) (rpow T j)]
  rw [← rpow_add, ← rpow_add, ← rpow_add, ← rpow_add]
  have hu : (r - i) + (r - (j + 1)) = (r - (i + 1)) + (r - j) := by omega
  have hT : i + (j + 1) = (i + 1) + j := by omega
  rw [hu, hT]
  exact sub_self_r _

end RingIdentities

-- ============================================================================
-- 4. Anisotropy of x^2 + y^2 + z^2 over Z (Family II) & Associativity Collapse
-- ============================================================================

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat n =>
    exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by
      rfl
    rw [h]
    exact Int.natCast_nonneg _

/-- Theorem 6 (Anisotropy of the Ternary Form x^2 + y^2 + z^2 over Z, Family II):
    Over Z (and hence over Q by clearing denominators), x^2 + y^2 + z^2 = 0
    forces x = y = z = 0. -/
theorem anisotropic_ternary_sum_squares (x y z : Int) :
    x * x + y * y + z * z = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
  intro h
  have hx : 0 ≤ x * x := int_sq_nonneg x
  have hy : 0 ≤ y * y := int_sq_nonneg y
  have hz : 0 ≤ z * z := int_sq_nonneg z
  have hx0 : x * x = 0 := by omega
  have hy0 : y * y = 0 := by omega
  have hz0 : z * z = 0 := by omega
  have f : ∀ a : Int, a * a = 0 → a = 0 := by
    intro a ha
    rcases Int.mul_eq_zero.mp ha with h1 | h1 <;> exact h1
  exact ⟨f x hx0, f y hy0, f z hz0⟩

/-- Helper: sum of products m_i * d_i for a list of pairs (m_i, d_i). -/
def assocSum : List (Nat × Nat) → Nat
  | [] => 0
  | (m, d) :: rest => m * d + assocSum rest

/-- Theorem 7 (Associativity Multiplicity Collapse, Step 3 of Theorem 1.3(a)):
    If e >= 1 and sum_{(m,d) in L} m * d = e with every m >= 1 and every d >= e,
    then L = [(1, e)] (unique minimal prime, length 1, minimal degree e). -/
theorem hilbert_associativity_collapse (e : Nat) (he : 1 ≤ e) (L : List (Nat × Nat))
    (h_all : ∀ p, p ∈ L → 1 ≤ p.1 ∧ e ≤ p.2)
    (h_sum : assocSum L = e) :
    L = [(1, e)] := by
  cases L with
  | nil =>
    simp [assocSum] at h_sum
    omega
  | cons p rest =>
    rcases p with ⟨m, d⟩
    have hp : 1 ≤ m ∧ e ≤ d := h_all (m, d) (List.Mem.head rest)
    have hmd : e ≤ m * d := by
      have h1 : 1 * e ≤ m * d := Nat.mul_le_mul hp.1 hp.2
      simpa using h1
    cases rest with
    | nil =>
      simp [assocSum] at h_sum
      have hm1 : m = 1 := by
        if hgt : 2 ≤ m then
          have : 2 * e ≤ m * d := Nat.mul_le_mul hgt hp.2
          omega
        else
          omega
      subst hm1
      simp at h_sum
      subst h_sum
      rfl
    | cons p2 rest2 =>
      rcases p2 with ⟨m2, d2⟩
      have hp2 : 1 ≤ m2 ∧ e ≤ d2 :=
        h_all (m2, d2) (List.Mem.tail _ (List.Mem.head rest2))
      have hmd2 : e ≤ m2 * d2 := by
        have h1 : 1 * e ≤ m2 * d2 := Nat.mul_le_mul hp2.1 hp2.2
        simpa using h1
      simp only [assocSum] at h_sum
      omega

end StrongRees
