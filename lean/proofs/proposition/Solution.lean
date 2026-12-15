import Mathlib
import Target

-- The private definitions mirror the frozen target and reduce to the same expressions.
private def iterate (step : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | i + 1, x => step (iterate step i x)

/-- Inverse of the cyclic net through level n minus two, extended by identity. -/
private def cyclicLowerNetInv (n x : Nat) : Nat :=
  if x = 1 then n - 2
  else if 2 ≤ x ∧ x ≤ n - 2 then x - 1
  else x

/-- Predecessor in the cycle starting at the penultimate label, then following
Definition 22's penultimate parking order. -/
private def penultimateCycleInv (n x : Nat) : Nat :=
  if x = 1 then n - 1
  else if n % 4 = 0 then
    if 2 ≤ x ∧ x ≤ n - 1 then x - 1 else x
  else
    let m := (n - 2) / 2
    if x = n - 1 then m + 1
    else if 2 ≤ x ∧ x ≤ m then x - 1
    else if x = 2 * m then m
    else if m + 1 ≤ x ∧ x < 2 * m then x + 1
    else x

/-- Theorem 18(b) gives the actual lower net as the cyclic lower net to the
power n minus one, composed with the penultimate parking cycle. The cyclic
lower net has order n minus two, so only one copy remains. -/
private def penultimateNetInv (n x : Nat) : Nat :=
  penultimateCycleInv n (cyclicLowerNetInv n x)

/-- The inverse array of Proposition 21 for even sizes. -/
private def targetState (n x : Nat) : Nat :=
  if x = 0 ∨ n < x then x
  else if n % 4 = 0 ∧ x = 1 then n - 1
  else if n % 4 = 0 ∧ x = 2 then n
  else n + 1 - x

/-- Definition 22's product, with the cyclic swap at size two. -/
private def topStep (n x : Nat) : Nat :=
  if n = 2 then targetState n x
  else iterate (penultimateNetInv n) n (targetState n x)

/-- Theorem 23(b)'s list starting at the top label, indexed by round. -/
private def residueZeroAt (n i : Nat) : Nat :=
  let count := (n - 4) / 4
  if i = 0 then n
  else if i ≤ 2 * count then
    let j := (i + 1) / 2
    if i % 2 = 1 then n - 1 - 4 * j else 4 * j + 2
  else if i ≤ 4 * count then
    let j := (i - (2 * count + 1)) / 2
    if i % 2 = 1 then n - 3 - 4 * j else 4 * j + 4
  else if i = 4 * count + 1 then 1
  else if i = 4 * count + 2 then n - 1
  else 2

/-- Label at an index in the penultimate net's support cycle for the
residue-two case, starting at n minus one. -/
private def supportAt (a j : Nat) : Nat :=
  if j = 0 then 4 * a + 1
  else if j ≤ a then 2 * j
  else 2 * (j - a) - 1

/-- The expanded first-return list, before moving the top label to the front. -/
private def expandedAt (a k : Nat) : Nat :=
  if k = 0 then 4 * a + 1
  else if k < 2 * a + 1 then
    let x := supportAt a (2 * ((k - 1) / 2) + 3)
    if k % 2 = 1 then x else 4 * a + 3 - x
  else if k = 2 * a + 1 then 2
  else
    let x := supportAt a (2 * ((k - (2 * a + 2)) / 2) + 2)
    if k % 2 = 0 then x else 4 * a + 3 - x

/-- Closed value at a round, including the initial top label at round zero. -/
private def closedAt (n i : Nat) : Nat :=
  if n = 2 then (if i = 0 then 2 else 1)
  else if n % 4 = 0 then residueZeroAt n i
  else
    let a := (n - 2) / 4
    let topIndex := if a % 2 = 0 then a else 3 * a + 2
    expandedAt a ((i + topIndex) % n)

private theorem iterate_cycle (step : Nat → Nat) (period : Nat) (hp : 0 < period)
    (label : Nat → Nat)
    (go : ∀ j < period, step (label j) = label ((j + (period - 1)) % period))
    (m j : Nat) (hj : j < period) :
    iterate step m (label j) = label ((j + m * (period - 1)) % period) := by
  induction m with
  | zero => simp [iterate, Nat.mod_eq_of_lt hj]
  | succ m ih =>
    rw [iterate, ih, go _ (Nat.mod_lt _ hp), Nat.mod_add_mod, Nat.succ_mul, Nat.add_assoc]

private def residueZeroEvenLabel (n j : Nat) : Nat :=
  if j = 0 then n - 1 else 2 * j

private theorem residueZero_even_cycle (J j : Nat) (hj : j < 2 * J + 2) :
    penultimateNetInv (4 * J + 4) (residueZeroEvenLabel (4 * J + 4) j) =
      residueZeroEvenLabel (4 * J + 4) ((j + (2 * J + 2 - 1)) % (2 * J + 2)) := by
  have hmod : (4 * J + 4) % 4 = 0 := by omega
  by_cases h0 : j = 0
  · subst j
    have hr : (0 + (2 * J + 2 - 1)) % (2 * J + 2) = 2 * J + 1 := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [hr, residueZeroEvenLabel, ite_true, ite_eq_right (by omega : 2 * J + 1 ≠ 0),
      penultimateNetInv, cyclicLowerNetInv, penultimateCycleInv, hmod, ite_true]
    split_ifs <;> omega
  · have hr : (j + (2 * J + 2 - 1)) % (2 * J + 2) = j - 1 := by
      have he : j + (2 * J + 2 - 1) = (j - 1) + (2 * J + 2) := by omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [hr, residueZeroEvenLabel, ite_eq_right h0, penultimateNetInv, cyclicLowerNetInv,
      penultimateCycleInv, hmod, ite_true]
    split_ifs <;> omega

private theorem residueZero_odd_cycle (J j : Nat) (hj : j < 2 * J + 1) :
    penultimateNetInv (4 * J + 4) (2 * j + 1) =
      2 * ((j + (2 * J + 1 - 1)) % (2 * J + 1)) + 1 := by
  have hmod : (4 * J + 4) % 4 = 0 := by omega
  by_cases h0 : j = 0
  · subst j
    have hr : (0 + (2 * J + 1 - 1)) % (2 * J + 1) = 2 * J := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [hr, penultimateNetInv, cyclicLowerNetInv, penultimateCycleInv, hmod, ite_true]
    split_ifs <;> omega
  · have hr : (j + (2 * J + 1 - 1)) % (2 * J + 1) = j - 1 := by
      have he : j + (2 * J + 1 - 1) = (j - 1) + (2 * J + 1) := by omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [hr, penultimateNetInv, cyclicLowerNetInv, penultimateCycleInv, hmod, ite_true]
    split_ifs <;> omega

private theorem iterate_fixed (f : Nat → Nat) (x : Nat) (hx : f x = x) (m : Nat) :
    iterate f m x = x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate, ih, hx]

private theorem residueZero_even_power (J j : Nat) (hj : j < 2 * J + 2) :
    iterate (penultimateNetInv (4 * J + 4)) (4 * J + 4) (residueZeroEvenLabel (4 * J + 4) j) =
      residueZeroEvenLabel (4 * J + 4) j := by
  rw [iterate_cycle _ (2 * J + 2) (by omega) _ (residueZero_even_cycle J) _ _ hj]
  have hmul : (4 * J + 4) * (2 * J + 2 - 1) = (2 * J + 2) * (2 * (2 * J + 2 - 1)) := by
    symm
    rw [← Nat.mul_assoc]
    congr 1
    omega
  rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

private theorem residueZero_odd_power (J j : Nat) (hj : j < 2 * J + 1) :
    iterate (penultimateNetInv (4 * J + 4)) (4 * J + 4) (2 * j + 1) =
      iterate (penultimateNetInv (4 * J + 4)) 2 (2 * j + 1) := by
  let label := fun j : Nat => 2 * j + 1
  change iterate _ _ (label j) = iterate _ _ (label j)
  rw [iterate_cycle _ (2 * J + 1) (by omega) label (residueZero_odd_cycle J) _ _ hj,
    iterate_cycle _ (2 * J + 1) (by omega) label (residueZero_odd_cycle J) _ _ hj]
  have hmul : (4 * J + 4) * (2 * J + 1 - 1) =
      2 * (2 * J + 1 - 1) + (2 * J + 1) * (2 * (2 * J + 1 - 1)) := by
    have he : 4 * J + 4 = (2 * J + 1) * 2 + 2 := by omega
    rw [he]
    ring
  rw [hmul, ← Nat.add_assoc, Nat.add_mul_mod_self_left]

private theorem residueZero_power (J x : Nat) :
    iterate (penultimateNetInv (4 * J + 4)) (4 * J + 4) x =
      if x % 2 = 1 ∧ 1 ≤ x ∧ x ≤ 4 * J + 1 then
        iterate (penultimateNetInv (4 * J + 4)) 2 x
      else x := by
  by_cases h : x % 2 = 1 ∧ 1 ≤ x ∧ x ≤ 4 * J + 1
  · rw [ite_eq_left h]
    have hx : x = 2 * (x / 2) + 1 := by omega
    conv => lhs; arg 3; rw [hx]
    conv => rhs; arg 3; rw [hx]
    exact residueZero_odd_power J (x / 2) (by omega)
  · rw [ite_eq_right h]
    by_cases hlast : x = 4 * J + 3
    · subst x
      simpa [residueZeroEvenLabel, show 4 * J + 4 - 1 = 4 * J + 3 by omega]
        using residueZero_even_power J 0 (by omega)
    · by_cases hrest : 2 ≤ x ∧ x ≤ 4 * J + 2
      · have hx : x = 2 * (x / 2) := by omega
        have hlabel : residueZeroEvenLabel (4 * J + 4) (x / 2) = x := by
          simp only [residueZeroEvenLabel, ite_eq_right (by omega : x / 2 ≠ 0)]
          omega
        rw [← hlabel]
        exact residueZero_even_power J _ (by omega)
      · apply iterate_fixed
        have hmod : (4 * J + 4) % 4 = 0 := by omega
        simp only [penultimateNetInv, cyclicLowerNetInv, penultimateCycleInv, hmod, ite_true]
        split_ifs <;> omega

private theorem residueZero_step (J x : Nat) :
    topStep (4 * J + 4) x =
      let y := targetState (4 * J + 4) x
      if y % 2 = 1 ∧ 1 ≤ y ∧ y ≤ 4 * J + 1 then
        iterate (penultimateNetInv (4 * J + 4)) 2 y
      else y := by
  unfold topStep
  rw [ite_eq_right (by omega : 4 * J + 4 ≠ 2)]
  exact residueZero_power J _

private theorem residueZero_inverse_odd (J y : Nat)
    (hy : y % 2 = 1 ∧ 1 ≤ y ∧ y ≤ 4 * J + 1) :
    penultimateNetInv (4 * J + 4) y = if y = 1 then 4 * J + 1 else y - 2 := by
  have hmod : (4 * J + 4) % 4 = 0 := by omega
  by_cases h₁ : y = 1
  · subst y
    simp (disch := omega) only [penultimateNetInv, cyclicLowerNetInv, penultimateCycleInv,
      hmod, ite_true, ite_eq_left, ite_eq_right]
    omega
  · simp (disch := omega) only [penultimateNetInv, cyclicLowerNetInv, penultimateCycleInv,
      hmod, ite_true, ite_eq_left, ite_eq_right]
    omega

private theorem residueZero_inverse_square (J y : Nat)
    (hy : y % 2 = 1 ∧ 1 ≤ y ∧ y ≤ 4 * J + 1) :
    iterate (penultimateNetInv (4 * J + 4)) 2 y =
      if y = 1 then (if J = 0 then 1 else 4 * J - 1) else
      if y = 3 then 4 * J + 1 else y - 4 := by
  change penultimateNetInv (4 * J + 4) (penultimateNetInv (4 * J + 4) y) = _
  rw [residueZero_inverse_odd J y hy]
  by_cases h₁ : y = 1
  · rw [ite_eq_left h₁]
    rw [residueZero_inverse_odd J _ (by omega)]
    split_ifs <;> omega
  · simp only [ite_eq_right h₁]
    rw [residueZero_inverse_odd J _ (by omega)]
    split_ifs <;> omega

private theorem residueZero_step_coord (J x : Nat) (hx : 1 ≤ x) (hxn : x ≤ 4 * J + 4) :
    topStep (4 * J + 4) x =
      if x = 1 then 4 * J + 3 else
      if x = 2 then 4 * J + 4 else
      if x % 2 = 1 then 4 * J + 5 - x else
      if x = 4 * J + 4 then (if J = 0 then 1 else 4 * J - 1) else
      if x = 4 * J + 2 then 4 * J + 1 else 4 * J + 1 - x := by
  have hmod : (4 * J + 4) % 4 = 0 := by omega
  by_cases h₁ : x = 1
  · simp (disch := omega) only [residueZero_step, targetState, hmod, true_and,
      ite_eq_left, ite_eq_right]
    omega
  by_cases h₂ : x = 2
  · simp (disch := omega) only [residueZero_step, targetState, hmod, true_and,
      ite_eq_left, ite_eq_right]
  have hy : targetState (4 * J + 4) x = 4 * J + 5 - x := by
    simp (disch := omega) only [targetState, hmod, true_and, ite_eq_right]
  rw [residueZero_step, hy, ite_eq_right h₁, ite_eq_right h₂]
  by_cases ho : x % 2 = 1
  · simp (disch := omega) only [ite_eq_left, ite_eq_right]
  · have hmem : (4 * J + 5 - x) % 2 = 1 ∧ 1 ≤ 4 * J + 5 - x ∧ 4 * J + 5 - x ≤ 4 * J + 1 := by omega
    rw [ite_eq_left hmem, ite_eq_right ho, residueZero_inverse_square J _ hmem]
    split_ifs <;> omega

private theorem residueZero_closed_range (J i : Nat) (hi : i < 4 * J + 4) :
    1 ≤ residueZeroAt (4 * J + 4) i ∧ residueZeroAt (4 * J + 4) i ≤ 4 * J + 4 := by
  have hcount : (4 * J + 4 - 4) / 4 = J := by omega
  simp only [residueZeroAt, hcount]
  split_ifs <;> omega

private def residueZeroNextValue (J i : Nat) : Nat :=
  if i + 1 < 4 * J + 4 then residueZeroAt (4 * J + 4) (i + 1) else 4 * J + 4

private theorem residueZero_next_initial (J : Nat) :
    topStep (4 * J + 4) (residueZeroAt (4 * J + 4) 0) = residueZeroNextValue J 0 := by
  rw [residueZero_step_coord J _ (residueZero_closed_range J 0 (by omega)).1
    (residueZero_closed_range J 0 (by omega)).2]
  have hc : (4 * J + 4 - 4) / 4 = J := by omega
  by_cases hJ : J = 0 <;>
    simp (disch := omega) only [residueZeroAt, residueZeroNextValue, hc, ite_eq_left,
      ite_eq_right, ite_true] <;> omega

private theorem residueZero_next_first (J i : Nat) (hi : 0 < i) (hfirst : i ≤ 2 * J) :
    topStep (4 * J + 4) (residueZeroAt (4 * J + 4) i) = residueZeroNextValue J i := by
  have hr := residueZero_closed_range J i (by omega)
  rw [residueZero_step_coord J _ hr.1 hr.2]
  have hc : (4 * J + 4 - 4) / 4 = J := by omega
  by_cases hl : i = 2 * J
  · subst i
    simp (disch := omega) only [residueZeroAt, residueZeroNextValue, hc, ite_eq_left, ite_eq_right] <;> omega
  by_cases he : i % 2 = 1 <;>
    simp (disch := omega) only [residueZeroAt, residueZeroNextValue, hc, ite_eq_left, ite_eq_right] <;> omega

private theorem residueZero_next_second (J i : Nat) (hfirst : 2 * J < i) (hsecond : i ≤ 4 * J) :
    topStep (4 * J + 4) (residueZeroAt (4 * J + 4) i) = residueZeroNextValue J i := by
  have hr := residueZero_closed_range J i (by omega)
  rw [residueZero_step_coord J _ hr.1 hr.2]
  have hc : (4 * J + 4 - 4) / 4 = J := by omega
  by_cases hl : i = 4 * J
  · subst i
    simp (disch := omega) only [residueZeroAt, residueZeroNextValue, hc, ite_eq_left, ite_eq_right, ite_true] <;> omega
  by_cases he : i % 2 = 1 <;>
    simp (disch := omega) only [residueZeroAt, residueZeroNextValue, hc, ite_eq_left, ite_eq_right] <;> omega

private theorem residueZero_next_last (J i : Nat) (hsecond : 4 * J < i) (hi : i < 4 * J + 4) :
    topStep (4 * J + 4) (residueZeroAt (4 * J + 4) i) = residueZeroNextValue J i := by
  have hr := residueZero_closed_range J i hi
  rw [residueZero_step_coord J _ hr.1 hr.2]
  have hc : (4 * J + 4 - 4) / 4 = J := by omega
  have hd : i = 4 * J + 1 ∨ i = 4 * J + 2 ∨ i = 4 * J + 3 := by omega
  rcases hd with rfl | rfl | rfl <;>
    simp (disch := omega) only [residueZeroAt, residueZeroNextValue, hc, ite_eq_left, ite_eq_right, ite_true] <;> omega

private theorem residueZero_next (J i : Nat) (hi : i < 4 * J + 4) :
    topStep (4 * J + 4) (residueZeroAt (4 * J + 4) i) = residueZeroNextValue J i := by
  by_cases hzero : i = 0
  · subst i
    exact residueZero_next_initial J
  by_cases hfirst : i ≤ 2 * J
  · exact residueZero_next_first J i (by omega) hfirst
  by_cases hsecond : i ≤ 4 * J
  · exact residueZero_next_second J i (by omega) hsecond
  exact residueZero_next_last J i (by omega) hi

private theorem residueZero_orbit (J i : Nat) (hi : i < 4 * J + 4) :
    iterate (topStep (4 * J + 4)) i (4 * J + 4) = residueZeroAt (4 * J + 4) i := by
  induction i with
  | zero => simp [iterate, residueZeroAt]
  | succ i ih =>
    rw [iterate, ih (by omega), residueZero_next J i (by omega)]
    unfold residueZeroNextValue
    rw [ite_eq_left (by omega)]

private theorem residueZero_return (J : Nat) :
    iterate (topStep (4 * J + 4)) (4 * J + 4) (4 * J + 4) = 4 * J + 4 := by
  have hsize : 4 * J + 4 = (4 * J + 3) + 1 := by omega
  conv => lhs; arg 2; rw [hsize]
  rw [iterate, residueZero_orbit J _ (by omega), residueZero_next J _ (by omega)]
  unfold residueZeroNextValue
  rw [ite_eq_right (by omega)]

private theorem residueZero_inj (J i j : Nat) (hi : i < 4 * J + 4) (hj : j < 4 * J + 4)
    (h : residueZeroAt (4 * J + 4) i = residueZeroAt (4 * J + 4) j) : i = j := by
  have hc : (4 * J + 4 - 4) / 4 = J := by omega
  simp only [residueZeroAt, hc] at h
  split_ifs at h <;> omega

private theorem residueTwo_inverse_coord (a x : Nat) (ha : 1 ≤ a) :
    penultimateNetInv (4 * a + 2) x =
      if x = 1 then 2 * a else
      if x = 2 then 4 * a + 1 else
      if 3 ≤ x ∧ x ≤ 2 * a + 1 then x - 2 else
      if x = 4 * a + 1 then 2 * a + 1 else x := by
  have hm : (4 * a + 2 - 2) / 2 = 2 * a := by omega
  have hmod : (4 * a + 2) % 4 ≠ 0 := by omega
  by_cases h₁ : x = 1
  · subst x
    simp (disch := omega) only [penultimateNetInv, cyclicLowerNetInv, penultimateCycleInv,
      hm, hmod, ite_eq_left, ite_eq_right, ite_true, ite_false]
  by_cases h₂ : x = 2
  · subst x
    simp (disch := omega) only [penultimateNetInv, cyclicLowerNetInv, penultimateCycleInv,
      hm, hmod, ite_eq_left, ite_eq_right, ite_true, ite_false]
    omega
  by_cases h₃ : 3 ≤ x ∧ x ≤ 2 * a + 1
  · simp (disch := omega) only [penultimateNetInv, cyclicLowerNetInv, penultimateCycleInv,
      hm, hmod, ite_eq_left, ite_eq_right, ite_true, ite_false]
    omega
  by_cases h₄ : x = 4 * a + 1
  · subst x
    simp (disch := omega) only [penultimateNetInv, cyclicLowerNetInv, penultimateCycleInv,
      hm, hmod, ite_eq_left, ite_eq_right, ite_true, ite_false]
  by_cases h₅ : 2 * a + 2 ≤ x ∧ x ≤ 4 * a
  · simp (disch := omega) only [penultimateNetInv, cyclicLowerNetInv, penultimateCycleInv,
      hm, hmod, ite_eq_left, ite_eq_right, ite_true, ite_false]
    omega
  simp (disch := omega) only [penultimateNetInv, cyclicLowerNetInv, penultimateCycleInv,
    hm, hmod, ite_eq_left, ite_eq_right, ite_true, ite_false]

private theorem residueTwo_support_cycle (a j : Nat) (ha : 1 ≤ a) (hj : j < 2 * a + 2) :
    penultimateNetInv (4 * a + 2) (supportAt a j) =
      supportAt a ((j + (2 * a + 2 - 1)) % (2 * a + 2)) := by
  rw [residueTwo_inverse_coord a _ ha]
  by_cases hzero : j = 0
  · subst j
    have hr : (0 + (2 * a + 2 - 1)) % (2 * a + 2) = 2 * a + 1 := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hr]
    simp (disch := omega) only [supportAt, ite_eq_left, ite_eq_right, ite_true, ite_false] <;> omega
  · have hr : (j + (2 * a + 2 - 1)) % (2 * a + 2) = j - 1 := by
      have he : j + (2 * a + 2 - 1) = (j - 1) + (2 * a + 2) := by omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hr]
    by_cases hj₁ : j = 1
    · subst j
      simp (disch := omega) only [supportAt, ite_eq_left, ite_eq_right, ite_true, ite_false] <;> omega
    by_cases hja : j ≤ a
    · simp (disch := omega) only [supportAt, ite_eq_left, ite_eq_right, ite_true, ite_false] <;> omega
    by_cases hja₁ : j = a + 1
    · subst j
      simp (disch := omega) only [supportAt, ite_eq_left, ite_eq_right, ite_true, ite_false] <;> omega
    simp (disch := omega) only [supportAt, ite_eq_left, ite_eq_right, ite_true, ite_false] <;> omega

private theorem residueTwo_support_power (a j : Nat) (ha : 1 ≤ a) (hj : j < 2 * a + 2) :
    iterate (penultimateNetInv (4 * a + 2)) (4 * a + 2) (supportAt a j) =
      supportAt a ((j + 2) % (2 * a + 2)) := by
  rw [iterate_cycle _ (2 * a + 2) (by omega) _ (fun j hj => residueTwo_support_cycle a j ha hj) _ _ hj]
  have he : 2 * a + 2 - 1 = 2 * a + 1 := by omega
  have hmul : (4 * a + 2) * (2 * a + 1) = 2 + (2 * a + 2) * (4 * a) := by ring
  rw [he, hmul, ← Nat.add_assoc, Nat.add_mul_mod_self_left]

private theorem residueTwo_support_bound (a j : Nat) (ha : 1 ≤ a) (hj : 2 ≤ j) (hj' : j < 2 * a + 2) :
    1 ≤ supportAt a j ∧ supportAt a j ≤ 2 * a + 1 ∧ supportAt a j ≠ 2 := by
  simp only [supportAt]
  split_ifs <;> omega

private theorem residueTwo_top (a x : Nat) (ha : 1 ≤ a) (hx : 1 ≤ x) (hx' : x ≤ 4 * a + 2) :
    topStep (4 * a + 2) x = iterate (penultimateNetInv (4 * a + 2)) (4 * a + 2) (4 * a + 3 - x) := by
  have hn : (4 * a + 2) % 4 ≠ 0 := by omega
  simp (disch := omega) only [topStep, targetState, hn, false_and, ite_eq_right, ite_false]

private theorem residueTwo_top_first (a : Nat) (ha : 1 ≤ a) :
    topStep (4 * a + 2) (supportAt a 0) = supportAt a 3 := by
  have h₁ : supportAt a 0 = 4 * a + 1 := by simp [supportAt]
  have h₂ : supportAt a 1 = 2 := by simp [supportAt, ha]
  rw [residueTwo_top _ _ ha (by omega) (by omega), h₁]
  have he : 4 * a + 3 - (4 * a + 1) = supportAt a 1 := by omega
  rw [he, residueTwo_support_power a 1 ha (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem residueTwo_top_second (a : Nat) (ha : 1 ≤ a) :
    topStep (4 * a + 2) (supportAt a 1) = supportAt a 2 := by
  have h₁ : supportAt a 0 = 4 * a + 1 := by simp [supportAt]
  have h₂ : supportAt a 1 = 2 := by simp [supportAt, ha]
  rw [residueTwo_top _ _ ha (by omega) (by omega), h₂]
  have he : 4 * a + 3 - 2 = supportAt a 0 := by omega
  rw [he, residueTwo_support_power a 0 ha (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem residueTwo_top_to_complement (a j : Nat) (ha : 1 ≤ a) (hj : 2 ≤ j)
    (hj' : j < 2 * a + 2) :
    topStep (4 * a + 2) (supportAt a j) = 4 * a + 3 - supportAt a j := by
  obtain ⟨h₁, h₂, h₃⟩ := residueTwo_support_bound a j ha hj hj'
  rw [residueTwo_top _ _ ha (by omega) (by omega)]
  apply iterate_fixed
  rw [residueTwo_inverse_coord _ _ ha]
  simp (disch := omega) only [ite_eq_right]

private theorem residueTwo_top_from_complement (a j : Nat) (ha : 1 ≤ a) (hj : 2 ≤ j)
    (hj' : j < 2 * a + 2) :
    topStep (4 * a + 2) (4 * a + 3 - supportAt a j) = supportAt a ((j + 2) % (2 * a + 2)) := by
  obtain ⟨h₁, h₂, _⟩ := residueTwo_support_bound a j ha hj hj'
  rw [residueTwo_top _ _ ha (by omega) (by omega)]
  have he : 4 * a + 3 - (4 * a + 3 - supportAt a j) = supportAt a j := by omega
  rw [he, residueTwo_support_power a j ha hj']

private theorem residueTwo_expanded_coord (a k : Nat) (ha : 1 ≤ a) :
    expandedAt a k =
      if k = 0 then supportAt a 0
      else if k < 2 * a + 1 then
        if k % 2 = 1 then supportAt a (k + 2) else 4 * a + 3 - supportAt a (k + 1)
      else if k = 2 * a + 1 then supportAt a 1
      else if k % 2 = 0 then supportAt a (k - 2 * a)
      else 4 * a + 3 - supportAt a (k - 2 * a - 1) := by
  have h₀ : supportAt a 0 = 4 * a + 1 := by simp [supportAt]
  have h₁ : supportAt a 1 = 2 := by simp [supportAt, ha]
  simp only [expandedAt, h₀, h₁]
  split_ifs <;> try rfl
  all_goals first
    | rw [show 2 * ((k - 1) / 2) + 3 = k + 2 by omega]
    | rw [show 2 * ((k - 1) / 2) + 3 = k + 1 by omega]
    | rw [show 2 * ((k - (2 * a + 2)) / 2) + 2 = k - 2 * a by omega]
    | rw [show 2 * ((k - (2 * a + 2)) / 2) + 2 = k - 2 * a - 1 by omega]

private theorem residueTwo_next_initial (a : Nat) (ha : 1 ≤ a) :
    topStep (4 * a + 2) (expandedAt a 0) = expandedAt a 1 := by
  simp (disch := omega) only [residueTwo_expanded_coord _ _ ha, ite_eq_left, ite_eq_right, ite_true]
  exact residueTwo_top_first a ha

private theorem residueTwo_next_first_odd (a k : Nat) (ha : 1 ≤ a)
    (hk : 0 < k) (hk' : k < 2 * a) (hodd : k % 2 = 1) :
    topStep (4 * a + 2) (expandedAt a k) = expandedAt a (k + 1) := by
  simp (disch := omega) only [residueTwo_expanded_coord _ _ ha, ite_eq_left, ite_eq_right]
  exact residueTwo_top_to_complement a (k + 2) ha (by omega) (by omega)

private theorem residueTwo_next_first_even (a k : Nat) (ha : 1 ≤ a)
    (hk : 0 < k) (hk' : k < 2 * a) (heven : k % 2 = 0) :
    topStep (4 * a + 2) (expandedAt a k) = expandedAt a (k + 1) := by
  simp (disch := omega) only [residueTwo_expanded_coord _ _ ha, ite_eq_left, ite_eq_right]
  rw [residueTwo_top_from_complement a (k + 1) ha (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem residueTwo_next_mid_even (a : Nat) (ha : 1 ≤ a) :
    topStep (4 * a + 2) (expandedAt a (2 * a)) = expandedAt a (2 * a + 1) := by
  simp (disch := omega) only [residueTwo_expanded_coord _ _ ha, ite_eq_left, ite_eq_right, ite_true]
  rw [residueTwo_top_from_complement a (2 * a + 1) ha (by omega) (by omega)]
  have hmod : (2 * a + 1 + 2) % (2 * a + 2) = 1 := by
    rw [show 2 * a + 1 + 2 = 1 + (2 * a + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]

private theorem residueTwo_next_mid_odd (a : Nat) (ha : 1 ≤ a) :
    topStep (4 * a + 2) (expandedAt a (2 * a + 1)) = expandedAt a (2 * a + 1 + 1) := by
  simp (disch := omega) only [residueTwo_expanded_coord _ _ ha, ite_eq_left, ite_eq_right, ite_true]
  rw [residueTwo_top_second a ha]
  congr 1
  omega

private theorem residueTwo_next_second_even (a k : Nat) (ha : 1 ≤ a)
    (hk : 2 * a + 1 < k) (hk' : k < 4 * a + 1) (heven : k % 2 = 0) :
    topStep (4 * a + 2) (expandedAt a k) = expandedAt a (k + 1) := by
  simp (disch := omega) only [residueTwo_expanded_coord _ _ ha, ite_eq_left, ite_eq_right]
  rw [residueTwo_top_to_complement a (k - 2 * a) ha (by omega) (by omega)]
  congr 2
  omega

private theorem residueTwo_next_second_odd (a k : Nat) (ha : 1 ≤ a)
    (hk : 2 * a + 1 < k) (hk' : k < 4 * a + 1) (hodd : k % 2 = 1) :
    topStep (4 * a + 2) (expandedAt a k) = expandedAt a (k + 1) := by
  simp (disch := omega) only [residueTwo_expanded_coord _ _ ha, ite_eq_left, ite_eq_right]
  rw [residueTwo_top_from_complement a (k - 2 * a - 1) ha (by omega) (by omega),
    Nat.mod_eq_of_lt (by omega)]
  congr 1
  omega

private theorem residueTwo_next_last (a : Nat) (ha : 1 ≤ a) :
    topStep (4 * a + 2) (expandedAt a (4 * a + 1)) = expandedAt a 0 := by
  simp (disch := omega) only [residueTwo_expanded_coord _ _ ha, ite_eq_left, ite_eq_right, ite_true]
  rw [residueTwo_top_from_complement a (4 * a + 1 - 2 * a - 1) ha (by omega) (by omega)]
  rw [show 4 * a + 1 - 2 * a - 1 + 2 = 2 * a + 2 by omega, Nat.mod_self]

private theorem residueTwo_expanded_next (a k : Nat) (ha : 1 ≤ a) (hk : k < 4 * a + 2) :
    topStep (4 * a + 2) (expandedAt a k) = expandedAt a ((k + 1) % (4 * a + 2)) := by
  by_cases hlast : k = 4 * a + 1
  · subst k
    rw [show 4 * a + 1 + 1 = 4 * a + 2 by omega, Nat.mod_self]
    exact residueTwo_next_last a ha
  rw [Nat.mod_eq_of_lt (by omega)]
  by_cases hzero : k = 0
  · subst k
    exact residueTwo_next_initial a ha
  by_cases hfirst : k < 2 * a
  · by_cases heven : k % 2 = 0
    · exact residueTwo_next_first_even a k ha (by omega) hfirst heven
    · exact residueTwo_next_first_odd a k ha (by omega) hfirst (by omega)
  by_cases hmid : k = 2 * a
  · subst k
    exact residueTwo_next_mid_even a ha
  by_cases hmid' : k = 2 * a + 1
  · subst k
    exact residueTwo_next_mid_odd a ha
  by_cases heven : k % 2 = 0
  · exact residueTwo_next_second_even a k ha (by omega) (by omega) heven
  · exact residueTwo_next_second_odd a k ha (by omega) (by omega) (by omega)

private def residueTwoOffset (a : Nat) : Nat :=
  if a % 2 = 0 then a else 3 * a + 2

private theorem residueTwo_offset_lt (a : Nat) (ha : 1 ≤ a) :
    residueTwoOffset a < 4 * a + 2 := by
  unfold residueTwoOffset
  split_ifs <;> omega

private theorem residueTwo_initial_label (a : Nat) (ha : 1 ≤ a) :
    expandedAt a (residueTwoOffset a) = 4 * a + 2 := by
  have hs : supportAt a (a + 1) = 1 := by
    simp (disch := omega) only [supportAt, ite_eq_left, ite_eq_right] <;> omega
  by_cases h : a % 2 = 0
  · simp (disch := omega) only [residueTwoOffset, residueTwo_expanded_coord _ _ ha,
      ite_eq_left, ite_eq_right, hs] <;> omega
  · simp (disch := omega) only [residueTwoOffset, residueTwo_expanded_coord _ _ ha,
      ite_eq_left, ite_eq_right]
    rw [show 3 * a + 2 - 2 * a - 1 = a + 1 by omega, hs]
    omega

private theorem residueTwo_orbit (a i : Nat) (ha : 1 ≤ a) :
    iterate (topStep (4 * a + 2)) i (4 * a + 2) =
      expandedAt a ((i + residueTwoOffset a) % (4 * a + 2)) := by
  induction i with
  | zero =>
    rw [iterate, Nat.zero_add, Nat.mod_eq_of_lt (residueTwo_offset_lt a ha), residueTwo_initial_label a ha]
  | succ i ih =>
    rw [iterate, ih, residueTwo_expanded_next a _ ha (Nat.mod_lt _ (by omega)),
      Nat.mod_add_mod, show i + residueTwoOffset a + 1 = i + 1 + residueTwoOffset a by omega]

private theorem residueTwo_pair (a j : Nat) (ha : 1 ≤ a) (hj : 2 ≤ j) (hj' : j < 2 * a + 2) :
    ∃ k < 4 * a + 1, expandedAt a k = supportAt a j ∧
      expandedAt a (k + 1) = 4 * a + 3 - supportAt a j := by
  by_cases he : j % 2 = 0
  · refine ⟨2 * a + j, by omega, ?_, ?_⟩
    · simp (disch := omega) only [residueTwo_expanded_coord _ _ ha, ite_eq_left, ite_eq_right]
      congr 1
      omega
    · simp (disch := omega) only [residueTwo_expanded_coord _ _ ha, ite_eq_left, ite_eq_right]
      congr 2
      omega
  · refine ⟨j - 2, by omega, ?_, ?_⟩
    · simp (disch := omega) only [residueTwo_expanded_coord _ _ ha, ite_eq_left, ite_eq_right]
      congr 1
      omega
    · simp (disch := omega) only [residueTwo_expanded_coord _ _ ha, ite_eq_left, ite_eq_right]
      congr 2
      omega

private theorem residueTwo_support_surj (a x : Nat) (ha : 1 ≤ a) (hx : 1 ≤ x)
    (hx' : x ≤ 2 * a + 1) (h₂ : x ≠ 2) :
    ∃ j, 2 ≤ j ∧ j < 2 * a + 2 ∧ supportAt a j = x := by
  by_cases he : x % 2 = 0
  · refine ⟨x / 2, by omega, by omega, ?_⟩
    simp (disch := omega) only [supportAt, ite_eq_left, ite_eq_right] <;> omega
  · refine ⟨a + 1 + x / 2, by omega, by omega, ?_⟩
    simp (disch := omega) only [supportAt, ite_eq_left, ite_eq_right] <;> omega

private theorem residueTwo_expanded_surj (a x : Nat) (ha : 1 ≤ a) (hx : 1 ≤ x)
    (hx' : x ≤ 4 * a + 2) : ∃ k < 4 * a + 2, expandedAt a k = x := by
  by_cases hmax : x = 4 * a + 1
  · exact ⟨0, by omega, by simpa [expandedAt] using hmax.symm⟩
  by_cases h₂ : x = 2
  · refine ⟨2 * a + 1, by omega, ?_⟩
    simp (disch := omega) only [expandedAt, ite_eq_left, ite_eq_right, ite_true]
    exact h₂.symm
  by_cases hlow : x ≤ 2 * a + 1
  · obtain ⟨j, hj, hj', hjx⟩ := residueTwo_support_surj a x ha hx hlow h₂
    obtain ⟨k, hk, hka, _⟩ := residueTwo_pair a j ha hj hj'
    exact ⟨k, by omega, hka.trans hjx⟩
  · obtain ⟨j, hj, hj', hjx⟩ :=
      residueTwo_support_surj a (4 * a + 3 - x) ha (by omega) (by omega) (by omega)
    obtain ⟨k, hk, _, hkb⟩ := residueTwo_pair a j ha hj hj'
    refine ⟨k + 1, by omega, ?_⟩
    rw [hkb, hjx]
    omega

private theorem residueZero_perm (J : Nat) :
    List.Perm ((List.range (4 * J + 4)).map (residueZeroAt (4 * J + 4)))
      ((List.range (4 * J + 4)).map Nat.succ) := by
  let n := 4 * J + 4
  let l := (List.range n).map (residueZeroAt n)
  let r := (List.range n).map Nat.succ
  have hl : l.Nodup := List.nodup_range.map_on (by
    intro x hx y hy eq
    exact residueZero_inj J x y (List.mem_range.mp hx) (List.mem_range.mp hy) eq)
  have hr : r.Nodup := List.nodup_range.map Nat.succ_injective
  have hsub : l.toFinset ⊆ r.toFinset := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨hb, hB⟩ := residueZero_closed_range J i (List.mem_range.mp hi)
    change 1 ≤ residueZeroAt n i at hb
    change residueZeroAt n i ≤ n at hB
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨residueZeroAt n i - 1, List.mem_range.mpr (by omega), by omega⟩
  have hcard : l.toFinset.card = r.toFinset.card := by
    rw [List.toFinset_card_of_nodup hl, List.toFinset_card_of_nodup hr]
    simp [l, r]
  exact List.perm_of_nodup_nodup_toFinset_eq hl hr (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm))

private theorem residueTwo_rotated_surj (a x : Nat) (ha : 1 ≤ a) (hx : 1 ≤ x)
    (hx' : x ≤ 4 * a + 2) :
    ∃ i < 4 * a + 2, expandedAt a ((i + residueTwoOffset a) % (4 * a + 2)) = x := by
  obtain ⟨k, hk, hkx⟩ := residueTwo_expanded_surj a x ha hx hx'
  have hbound := residueTwo_offset_lt a ha
  by_cases hrs : residueTwoOffset a ≤ k
  · refine ⟨k - residueTwoOffset a, by omega, ?_⟩
    rw [Nat.sub_add_cancel hrs, Nat.mod_eq_of_lt hk, hkx]
  · refine ⟨k + (4 * a + 2) - residueTwoOffset a, by omega, ?_⟩
    rw [Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hk, hkx]

private theorem residueTwo_perm (a : Nat) (ha : 1 ≤ a) :
    List.Perm ((List.range (4 * a + 2)).map
      (fun i => expandedAt a ((i + residueTwoOffset a) % (4 * a + 2))))
      ((List.range (4 * a + 2)).map Nat.succ) := by
  let n := 4 * a + 2
  let f : Nat → Nat := fun i => expandedAt a ((i + residueTwoOffset a) % n)
  let l := (List.range n).map f
  let r := (List.range n).map Nat.succ
  have hs : r ⊆ l := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, hi, eq⟩ := residueTwo_rotated_surj a (j + 1) ha (by omega) (by
      have hj' := List.mem_range.mp hj
      omega)
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, eq⟩
  have hr : r.Nodup := List.nodup_range.map Nat.succ_injective
  obtain ⟨w, hperm, hsub⟩ := hr.subperm hs
  have hlen : w.length = l.length := by rw [hperm.length_eq]; simp [l, r]
  rw [hsub.eq_of_length hlen] at hperm
  exact hperm

private theorem parking_formula :
    ∀ n : Nat, 2 ≤ n → n % 2 = 0 →
      (∀ i : Nat, i < n → closedAt n i = iterate (topStep n) i n) ∧
      iterate (topStep n) n n = n ∧
      List.Perm ((List.range n).map (closedAt n)) ((List.range n).map Nat.succ) := by
  intro n hn he
  by_cases hn₂ : n = 2
  · subst n
    refine ⟨?_, by decide +kernel, by decide +kernel⟩
    intro i hi
    interval_cases i <;> decide +kernel
  by_cases hzero : n % 4 = 0
  · let J := (n - 4) / 4
    have hsize : n = 4 * J + 4 := by dsimp [J]; omega
    clear_value J
    subst n
    have hclosed : closedAt (4 * J + 4) = residueZeroAt (4 * J + 4) := by
      funext i
      simp (disch := omega) only [closedAt, ite_eq_left, ite_eq_right]
    rw [hclosed]
    exact ⟨fun i hi => (residueZero_orbit J i hi).symm, residueZero_return J, residueZero_perm J⟩
  · let a := (n - 2) / 4
    have hsize : n = 4 * a + 2 := by dsimp [a]; omega
    clear_value a
    subst n
    have ha : 1 ≤ a := by omega
    have ha' : (4 * a + 2 - 2) / 4 = a := by omega
    have hclosed : closedAt (4 * a + 2) =
        fun i => expandedAt a ((i + residueTwoOffset a) % (4 * a + 2)) := by
      funext i
      simp (disch := omega) only [closedAt, ha', residueTwoOffset, ite_eq_right]
    rw [hclosed]
    refine ⟨fun i _ => (residueTwo_orbit a i ha).symm, ?_, residueTwo_perm a ha⟩
    rw [residueTwo_orbit a _ ha, Nat.add_mod_left, Nat.mod_eq_of_lt (residueTwo_offset_lt a ha)]
    exact residueTwo_initial_label a ha

theorem wishpool_solution : wishpool_target_prop := by
  have htarget : wishpool_target_prop =
      (∀ n : Nat, 2 ≤ n → n % 2 = 0 →
        (∀ i : Nat, i < n → closedAt n i = iterate (topStep n) i n) ∧
        iterate (topStep n) n n = n ∧
        List.Perm ((List.range n).map (closedAt n)) ((List.range n).map Nat.succ)) := by
    rfl'
  rw [htarget]
  exact parking_formula
