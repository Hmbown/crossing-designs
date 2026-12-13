import Std

/-! The integer switch identity, the injection of crossing pairs into opposite groups,
the exterior construction, and the 16-term eight-symbol construction.
The lower bound over arbitrary real coefficients is proved in the paper. -/
namespace Crossing

def sumZ {X : Type} (xs : List X) (f : X → Int) : Int :=
  match xs with
  | [] => 0
  | x :: r => f x + sumZ r f

def kron {α : Type} [DecidableEq α] (a b : α) : Int :=
  if a = b then 1 else 0

/-- A crossing design on rows `ρ`, columns `κ`, group labels `γ`. -/
structure Design (ρ κ γ : Type) where
  grp : ρ → κ → γ
  /-- `false`: layout 1, cut `(i,a)|(j,b)`. `true`: layout 2, cut `(i,b)|(j,a)`. -/
  lay2 : γ → Bool
  sgn : ρ → κ → Int
  sgn_sq : ∀ i a, sgn i a * sgn i a = 1
  row_inj : ∀ i a b, grp i a = grp i b → a = b
  col_inj : ∀ i j a, grp i a = grp j a → i = j
  cross : ∀ i j a b, i ≠ j → a ≠ b → grp i a = grp j b →
    grp i b = grp j a ∧ lay2 (grp i b) = !lay2 (grp i a) ∧
      sgn i a * sgn j b + sgn i b * sgn j a = 0

variable {ρ κ γ : Type}

/-- The `±1` vector of group `g`. -/
def Design.factor [DecidableEq γ] (D : Design ρ κ γ) (g : γ) (i : ρ) (a : κ) : Int :=
  if D.grp i a = g then D.sgn i a else 0

/-- The rank-one term of group `g`, in its own layout. -/
def Design.term [DecidableEq γ] (D : Design ρ κ γ) (g : γ) (i j : ρ) (a b : κ) : Int :=
  if D.lay2 g then D.factor g i b * D.factor g j a else D.factor g i a * D.factor g j b

private theorem sumZ_add' {X : Type} (xs : List X) (f g : X → Int) :
    sumZ xs (fun x => f x + g x) = sumZ xs f + sumZ xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sumZ, ih]; omega

private theorem sumZ_eq_zero {X : Type} (xs : List X) (f : X → Int)
    (h : ∀ x ∈ xs, f x = 0) : sumZ xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumZ]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

/-- A sum supported on one element of a duplicate-free list. -/
theorem sumZ_single {X : Type} [DecidableEq X] (xs : List X) (x0 : X) (f : X → Int)
    (hnd : xs.Nodup) (hmem : x0 ∈ xs) (h0 : ∀ x, x ≠ x0 → f x = 0) :
    sumZ xs f = f x0 := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    have hx := List.nodup_cons.mp hnd
    simp only [sumZ]
    by_cases hxe : x = x0
    · subst hxe
      rw [sumZ_eq_zero xs f (fun y hy => h0 y (fun hyx => hx.1 (by rw [← hyx]; exact hy)))]
      omega
    · have hin : x0 ∈ xs := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h.symm hxe
        · exact h
      rw [h0 x hxe, ih hx.2 hin]
      omega

/-- Closed form of the full term sum: one layout-1 contribution and one layout-2 contribution.
Only the two groups through `(i,a)` and `(i,b)` have to be in the list. -/
theorem design_term_sum_local [DecidableEq γ] (D : Design ρ κ γ) (groups : List γ) (hnd : groups.Nodup)
    (i j : ρ) (a b : κ) (hia : D.grp i a ∈ groups) (hib : D.grp i b ∈ groups) :
    sumZ groups (fun g => D.term g i j a b) =
      (if D.lay2 (D.grp i a) then 0
        else D.sgn i a * (if D.grp j b = D.grp i a then D.sgn j b else 0)) +
      (if D.lay2 (D.grp i b)
        then D.sgn i b * (if D.grp j a = D.grp i b then D.sgn j a else 0) else 0) := by
  have hsplit : ∀ g, D.term g i j a b =
      (if D.lay2 g then 0 else D.factor g i a * D.factor g j b) +
      (if D.lay2 g then D.factor g i b * D.factor g j a else 0) := by
    intro g
    unfold Design.term
    cases D.lay2 g <;> simp
  have h1 : sumZ groups (fun g => if D.lay2 g then 0 else D.factor g i a * D.factor g j b) =
      (if D.lay2 (D.grp i a) then 0
        else D.sgn i a * (if D.grp j b = D.grp i a then D.sgn j b else 0)) := by
    rw [sumZ_single groups (D.grp i a) _ hnd hia]
    · simp [Design.factor]
    · intro g hg
      have : D.factor g i a = 0 := by
        unfold Design.factor
        split
        · rename_i h; exact absurd h.symm hg
        · rfl
      simp [this]
  have h2 : sumZ groups (fun g => if D.lay2 g then D.factor g i b * D.factor g j a else 0) =
      (if D.lay2 (D.grp i b)
        then D.sgn i b * (if D.grp j a = D.grp i b then D.sgn j a else 0) else 0) := by
    rw [sumZ_single groups (D.grp i b) _ hnd hib]
    · simp [Design.factor]
    · intro g hg
      have : D.factor g i b = 0 := by
        unfold Design.factor
        split
        · rename_i h; exact absurd h.symm hg
        · rfl
      simp [this]
  rw [show (fun g => D.term g i j a b) = (fun g =>
      (if D.lay2 g then 0 else D.factor g i a * D.factor g j b) +
      (if D.lay2 g then D.factor g i b * D.factor g j a else 0)) from funext hsplit,
    sumZ_add', h1, h2]

set_option linter.unusedSimpArgs false in
/-- Every crossing design is an exact integer switch identity:
`∑_g Y_g(i,j,a,b) = [i=j][a=b]`, one rank-one `±1` term per group. -/
theorem design_switch_exact_local [DecidableEq ρ] [DecidableEq κ] [DecidableEq γ] (D : Design ρ κ γ) (groups : List γ) (hnd : groups.Nodup)
    (i j : ρ) (a b : κ) (hia : D.grp i a ∈ groups) (hib : D.grp i b ∈ groups) :
    sumZ groups (fun g => D.term g i j a b) = kron i j * kron a b := by
  rw [design_term_sum_local D groups hnd i j a b hia hib]
  by_cases hij : i = j
  · subst hij
    by_cases hab : a = b
    · subst hab
      have hs := D.sgn_sq i a
      cases hl : D.lay2 (D.grp i a) <;> simp [kron, hs]
    · have hne1 : ¬ D.grp i b = D.grp i a := fun h => hab (D.row_inj i b a h).symm
      have hne2 : ¬ D.grp i a = D.grp i b := fun h => hab (D.row_inj i a b h)
      simp [kron, hab, hne1, hne2]
  · by_cases hab : a = b
    · subst hab
      have hne : ¬ D.grp j a = D.grp i a := fun h => hij (D.col_inj j i a h).symm
      simp [kron, hij, hne]
    · by_cases h1 : D.grp j b = D.grp i a
      · obtain ⟨hg, hl, hs⟩ := D.cross i j a b hij hab h1.symm
        cases hla : D.lay2 (D.grp i a)
        · rw [hla] at hl
          simp only [Bool.not_false] at hl
          have hl' : D.lay2 (D.grp j a) = true := hg ▸ hl
          simpa [kron, hij, hl, hl', h1, hg] using hs
        · rw [hla] at hl
          simp only [Bool.not_true] at hl
          simp [kron, hij, hl]
      · have h2 : ¬ D.grp j a = D.grp i b := fun h =>
          h1 (D.cross i j b a hij (fun hba => hab hba.symm) h.symm).1.symm
        simp [kron, hij, h1, h2]

theorem design_term_sum [DecidableEq γ] (D : Design ρ κ γ) (groups : List γ) (hnd : groups.Nodup)
    (hall : ∀ i a, D.grp i a ∈ groups) (i j : ρ) (a b : κ) :
    sumZ groups (fun g => D.term g i j a b) =
      (if D.lay2 (D.grp i a) then 0
        else D.sgn i a * (if D.grp j b = D.grp i a then D.sgn j b else 0)) +
      (if D.lay2 (D.grp i b)
        then D.sgn i b * (if D.grp j a = D.grp i b then D.sgn j a else 0) else 0) :=
  design_term_sum_local D groups hnd i j a b (hall i a) (hall i b)

theorem design_switch_exact [DecidableEq ρ] [DecidableEq κ] [DecidableEq γ] (D : Design ρ κ γ) (groups : List γ) (hnd : groups.Nodup)
    (hall : ∀ i a, D.grp i a ∈ groups) (i j : ρ) (a b : κ) :
    sumZ groups (fun g => D.term g i j a b) = kron i j * kron a b :=
  design_switch_exact_local D groups hnd i j a b (hall i a) (hall i b)


/-- If two pairs of cells of one group `S` cross into the same group, they are the same pair. -/
theorem cross_pairs_distinct (D : Design ρ κ γ) (S : γ) (i j i' j' : ρ) (a b a' b' : κ)
    (hi : D.grp i a = S) (hj : D.grp j b = S) (hi' : D.grp i' a' = S) (hj' : D.grp j' b' = S)
    (hij : i ≠ j) (hij' : i' ≠ j') (hT : D.grp i b = D.grp i' b') :
    (i = i' ∧ j = j') ∨ (i = j' ∧ j = i') := by
  have hab : a ≠ b := fun h => hij (D.col_inj i j a (by rw [hi, h, hj]))
  have hab' : a' ≠ b' := fun h => hij' (D.col_inj i' j' a' (by rw [hi', h, hj']))
  obtain ⟨hc, hl, _⟩ := D.cross i j a b hij hab (by rw [hi, hj])
  obtain ⟨hc', _, _⟩ := D.cross i' j' a' b' hij' hab' (by rw [hi', hj'])
  by_cases e1 : i = i'
  · subst e1
    have hb : b = b' := D.row_inj i b b' hT
    subst hb
    exact Or.inl ⟨rfl, D.col_inj j j' b (by rw [hj, hj'])⟩
  by_cases e2 : i = j'
  · subst e2
    have hb : b = a' := D.row_inj i b a' (by rw [hT, hc'])
    subst hb
    exact Or.inr ⟨rfl, D.col_inj j i' b (by rw [hj, hi'])⟩
  by_cases e3 : j = i'
  · subst e3
    have hb : a = b' := D.row_inj j a b' (by rw [← hc, hT])
    subst hb
    exact Or.inr ⟨D.col_inj i j' a (by rw [hi, hj']), rfl⟩
  by_cases e4 : j = j'
  · subst e4
    have hb : a = a' := D.row_inj j a a' (by rw [← hc, hT, hc'])
    subst hb
    exact Or.inl ⟨D.col_inj i i' a (by rw [hi, hi']), rfl⟩
  · exfalso
    have hbb : b ≠ b' := fun h => e1 (D.col_inj i i' b (by rw [hT, h]))
    have hlay1 := (D.cross i i' b b' e1 hbb hT).2.1
    have hab2 : a ≠ b' := fun h => e2 (D.col_inj i j' a (by rw [hi, h, hj']))
    have hlay2 := (D.cross i j' a b' e2 hab2 (by rw [hi, hj'])).2.1
    rw [hl] at hlay1
    rw [hlay1] at hlay2
    cases hla : D.lay2 (D.grp i a) <;> rw [hla] at hlay2 <;> cases hlay2

/-- Crossed group labels of all pairs of a list of cells (first cell's row, second's column). -/
def crossPairs (D : Design ρ κ γ) : List (ρ × κ) → List γ
  | [] => []
  | c :: cs => cs.map (fun d => D.grp c.1 d.2) ++ crossPairs D cs

/-- `C(n, 2)`. -/
def pairCount : Nat → Nat
  | 0 => 0
  | n + 1 => n + pairCount n

theorem pairCount_formula (n : Nat) : 2 * pairCount n + n = n * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hsq : (k + 1) * (k + 1) = k * k + k + k + 1 := by
      rw [Nat.add_mul, Nat.mul_add]
      omega
    simp only [pairCount]
    omega

theorem crossPairs_length (D : Design ρ κ γ) (cells : List (ρ × κ)) :
    (crossPairs D cells).length = pairCount cells.length := by
  induction cells with
  | nil => rfl
  | cons c cs ih => simp [crossPairs, pairCount, ih]

/-- Cells of one group `S` in pairwise distinct rows. -/
def InGroup (D : Design ρ κ γ) (S : γ) (c d : ρ × κ) : Prop :=
  c.1 ≠ d.1 ∧ D.grp c.1 c.2 = S ∧ D.grp d.1 d.2 = S

private theorem mem_crossPairs (D : Design ρ κ γ) (S : γ) (cells : List (ρ × κ))
    (hp : cells.Pairwise (InGroup D S)) (g : γ) (hg : g ∈ crossPairs D cells) :
    ∃ e e', e ∈ cells ∧ e' ∈ cells ∧ InGroup D S e e' ∧ g = D.grp e.1 e'.2 := by
  induction cells with
  | nil => cases hg
  | cons c cs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hp
    rcases List.mem_append.mp hg with h | h
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
      exact ⟨c, d, List.mem_cons_self .., List.mem_cons_of_mem _ hd, hhead d hd, rfl⟩
    · obtain ⟨e, e', he, he', hr, rfl⟩ := ih htail h
      exact ⟨e, e', List.mem_cons_of_mem _ he, List.mem_cons_of_mem _ he', hr, rfl⟩

theorem crossPairs_nodup (D : Design ρ κ γ) (S : γ) (cells : List (ρ × κ))
    (hp : cells.Pairwise (InGroup D S)) : (crossPairs D cells).Nodup := by
  induction cells with
  | nil => exact List.Pairwise.nil
  | cons c cs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hp
    refine List.nodup_append.mpr ⟨?_, ih htail, ?_⟩
    · refine List.pairwise_map.mpr (htail.imp ?_)
      intro d d' hdd heq
      have hcol : d.2 = d'.2 := D.row_inj c.1 d.2 d'.2 heq
      exact hdd.1 (D.col_inj d.1 d'.1 d.2 (by rw [hdd.2.1, hcol, hdd.2.2]))
    · intro x hx y hy hxy
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
      obtain ⟨e, e', he, he', hr, rfl⟩ := mem_crossPairs D S cs htail y hy
      have hcd := hhead d hd
      rcases cross_pairs_distinct D S c.1 d.1 e.1 e'.1 c.2 d.2 e.2 e'.2
        hcd.2.1 hcd.2.2 hr.2.1 hr.2.2 hcd.1 hr.1 hxy with h | h
      · exact (hhead e he).1 h.1
      · exact (hhead e' he').1 h.1

private theorem crossPairs_layout (D : Design ρ κ γ) (S : γ) (cells : List (ρ × κ))
    (hp : cells.Pairwise (InGroup D S)) (g : γ) (hg : g ∈ crossPairs D cells) :
    D.lay2 g = !D.lay2 S ∧ ∃ i a, D.grp i a = g := by
  obtain ⟨e, e', _, _, hr, rfl⟩ := mem_crossPairs D S cells hp g hg
  have hab : e.2 ≠ e'.2 := fun h => hr.1 (D.col_inj e.1 e'.1 e.2 (by rw [hr.2.1, h, hr.2.2]))
  have hl := (D.cross e.1 e'.1 e.2 e'.2 hr.1 hab (by rw [hr.2.1, hr.2.2])).2.1
  rw [hr.2.1] at hl
  exact ⟨hl, e.1, e'.2, rfl⟩

/-- Pigeonhole: a duplicate-free list inside another list is no longer. -/
theorem nodup_subset_length {X : Type} [DecidableEq X] (l₁ : List X) :
    ∀ l₂ : List X, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
  induction l₁ with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons x xs ih =>
    intro l₂ hnd hsub
    have hx := List.nodup_cons.mp hnd
    have hmem : x ∈ l₂ := hsub x (List.mem_cons_self ..)
    have hrest : ∀ y ∈ xs, y ∈ l₂.erase x := fun y hy =>
      (List.mem_erase_of_ne (fun h => hx.1 (by rw [← h]; exact hy))).mpr (hsub y (List.mem_cons_of_mem _ hy))
    have hlen := ih (l₂.erase x) hx.2 hrest
    rw [List.length_erase_of_mem hmem] at hlen
    have hpos : 0 < l₂.length := List.length_pos_of_mem hmem
    simp only [List.length_cons]
    omega

/-- A group of `k` cells forces at least `C(k,2)` groups of the opposite layout:
with `r/2` groups per layout and `N = k r` cells this is `k^2 (k-1) ≤ N`. -/
theorem pairs_le_opposite_groups [DecidableEq γ] (D : Design ρ κ γ) (S : γ) (cells : List (ρ × κ))
    (hp : cells.Pairwise (InGroup D S)) (others : List γ)
    (hothers : ∀ g, D.lay2 g = !D.lay2 S → (∃ i a, D.grp i a = g) → g ∈ others) :
    pairCount cells.length ≤ others.length := by
  rw [← crossPairs_length D cells]
  refine nodup_subset_length _ others (crossPairs_nodup D S cells hp) ?_
  intro g hg
  obtain ⟨hl, hex⟩ := crossPairs_layout D S cells hp g hg
  exact hothers g hl hex

/-! ### The exterior family

Rows are natural numbers, columns are sets of natural numbers (indicator functions). The cell
`(i, A)` lies in layout 1 with group `A ∪ {i}` when `i ∉ A`, and in layout 2 with group
`A \ {i}` when `i ∈ A`; its sign is the parity of the number of elements of `A` below `i`.
Restricted to rows `< 2b` and `b`-element columns this is `D(2b, C(2b,b), b+1)`. -/

/-- Toggle membership of `i`. -/
def flipAt (i : Nat) (A : Nat → Bool) : Nat → Bool := fun x => if x = i then !A x else A x

/-- Number of elements of `A` below `n`. -/
def below (A : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => below A n + (if A n then 1 else 0)

def extSgn (i : Nat) (A : Nat → Bool) : Int := if below A i % 2 = 0 then 1 else -1

theorem below_congr (A B : Nat → Bool) (n : Nat) (h : ∀ x, x < n → A x = B x) :
    below A n = below B n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [below]
    rw [ih (fun x hx => h x (Nat.lt_succ_of_lt hx)), h n (Nat.lt_succ_self n)]

/-- Toggling one element below `n` changes the parity of the count. -/
theorem below_flip_parity (A B : Nat → Bool) (i n : Nat) (hi : i < n) (hflip : B i = !A i)
    (h : ∀ x, x < n → x ≠ i → A x = B x) : (below A n + below B n) % 2 = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [below]
    by_cases hin : n = i
    · have hc : below A n = below B n :=
        below_congr A B n (fun x hx => h x (Nat.lt_succ_of_lt hx) (by omega))
      rw [hc, hin, hflip]
      cases A i <;> simp <;> omega
    · have hlt : i < n := by omega
      have hp := ih hlt (fun x hx hxi => h x (Nat.lt_succ_of_lt hx) hxi)
      rw [h n (Nat.lt_succ_self n) hin]
      cases B n <;> simp <;> omega

private theorem parity_sign_cancel (x y z : Nat) (h : (y + z) % 2 = 1) :
    (if x % 2 = 0 then (1 : Int) else -1) * (if z % 2 = 0 then (1 : Int) else -1) +
      (if x % 2 = 0 then (1 : Int) else -1) * (if y % 2 = 0 then (1 : Int) else -1) = 0 := by
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz <;>
    first
      | (exfalso; omega)
      | simp [hx, hy, hz]

private theorem parity_sign_cancel' (x y z : Nat) (h : (y + z) % 2 = 1) :
    (if y % 2 = 0 then (1 : Int) else -1) * (if x % 2 = 0 then (1 : Int) else -1) +
      (if z % 2 = 0 then (1 : Int) else -1) * (if x % 2 = 0 then (1 : Int) else -1) = 0 := by
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz <;>
    first
      | (exfalso; omega)
      | simp [hx, hy, hz]

/-- The exterior design on all rows and all column sets. -/
def exteriorDesign : Design Nat (Nat → Bool) (Bool × (Nat → Bool)) where
  grp i A := (A i, flipAt i A)
  lay2 g := g.1
  sgn := extSgn
  sgn_sq i A := by unfold extSgn; split <;> rfl
  row_inj i A B h := by
    have h1 : A i = B i := congrArg Prod.fst h
    have h2 : ∀ x, flipAt i A x = flipAt i B x := fun x => congrFun (congrArg Prod.snd h) x
    funext x
    by_cases hx : x = i
    · rw [hx]; exact h1
    · have := h2 x
      simpa [flipAt, hx] using this
  col_inj i j A h := by
    by_cases hij : i = j
    · exact hij
    · exfalso
      have h2 : flipAt i A i = flipAt j A i := congrFun (congrArg Prod.snd h) i
      simp [flipAt, hij] at h2
  cross i j A B hij _ h := by
    have h1 : A i = B j := congrArg Prod.fst h
    have h2 : ∀ x, flipAt i A x = flipAt j B x := fun x => congrFun (congrArg Prod.snd h) x
    have hji : j ≠ i := fun e => hij e.symm
    have hBi : B i = !A i := by
      have := h2 i
      simp [flipAt, hij] at this
      rw [this]; simp
    have hBj : B j = !A j := by
      have := h2 j
      simp [flipAt, hji] at this
      rw [this]; simp
    have hoff : ∀ x, x ≠ i → x ≠ j → A x = B x := by
      intro x hxi hxj
      have := h2 x
      simpa [flipAt, hxi, hxj] using this
    have e1 : B i = A j := by
      rw [hBi, h1, hBj]; simp
    have e2 : flipAt i B = flipAt j A := by
      funext x
      by_cases hxi : x = i
      · rw [hxi]; simp [flipAt, hij, hBi]
      · by_cases hxj : x = j
        · rw [hxj]; simp [flipAt, hji, hBj]
        · simp [flipAt, hxi, hxj, hoff x hxi hxj]
    refine ⟨?_, ?_, ?_⟩
    · show (B i, flipAt i B) = (A j, flipAt j A)
      rw [e1, e2]
    · show B i = !A i
      exact hBi
    · show extSgn i A * extSgn j B + extSgn i B * extSgn j A = 0
      unfold extSgn
      rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
      · have ei : below A i = below B i :=
          below_congr A B i (fun x hx => hoff x (by omega) (by omega))
        have pj := below_flip_parity A B i j hlt hBi (fun x _ hxi => hoff x hxi (by omega))
        rw [ei]
        exact parity_sign_cancel (below B i) (below A j) (below B j) pj
      · have ej : below A j = below B j :=
          below_congr A B j (fun x hx => hoff x (by omega) (by omega))
        have pi := below_flip_parity A B j i hgt hBj (fun x _ hxj => hoff x (by omega) hxj)
        rw [ej]
        exact parity_sign_cancel' (below B j) (below A i) (below B i) pi

open Classical in
/-- The exterior design is an exact switch identity: on any duplicate-free list of groups
containing the two groups through `(i,A)` and `(i,B)`, the rank-one `±1` terms sum to
`[i=j][A=B]`. This is `a_i a_j^* + a_j^* a_i = [i=j]`. -/
theorem exterior_switch_exact (groups : List (Bool × (Nat → Bool))) (hnd : groups.Nodup)
    (i j : Nat) (A B : Nat → Bool)
    (hA : exteriorDesign.grp i A ∈ groups) (hB : exteriorDesign.grp i B ∈ groups) :
    sumZ groups (fun g => exteriorDesign.term g i j A B) = kron i j * kron A B :=
  design_switch_exact_local exteriorDesign groups hnd i j A B hA hB

/-- A layout-1 group is a set `S`: its cells are `(x, S \ {x})` for `x ∈ S`. -/
theorem exterior_group_layout1 (S : Nat → Bool) (x : Nat) (hx : S x = true) :
    exteriorDesign.grp x (flipAt x S) = (false, S) := by
  show (flipAt x S x, flipAt x (flipAt x S)) = (false, S)
  have h1 : flipAt x S x = false := by simp [flipAt, hx]
  have h2 : flipAt x (flipAt x S) = S := by
    funext y
    by_cases hy : y = x <;> simp [flipAt, hy]
  rw [h1, h2]

/-- A layout-2 group is a set `T`: its cells are `(x, T ∪ {x})` for `x ∉ T`. -/
theorem exterior_group_layout2 (T : Nat → Bool) (x : Nat) (hx : T x = false) :
    exteriorDesign.grp x (flipAt x T) = (true, T) := by
  show (flipAt x T x, flipAt x (flipAt x T)) = (true, T)
  have h1 : flipAt x T x = true := by simp [flipAt, hx]
  have h2 : flipAt x (flipAt x T) = T := by
    funext y
    by_cases hy : y = x <;> simp [flipAt, hy]
  rw [h1, h2]

/-! ### The closed-form `8 × 8` design: `r = 16`, `C = 96` -/

/-- Hamming weight of a 3-bit number. -/
def wt3 (t : Nat) : Nat := t % 2 + t / 2 % 2 + t / 4 % 2

/-- Tag `t = i + a` in `F_2^3`. -/
def tag8 (i a : Fin 8) : Nat := Nat.xor i.val a.val

/-- `h(t) = t` if `wt(t)` is odd, else `t + 111`. -/
def hyp8 (t : Nat) : Nat := if wt3 t % 2 = 1 then t else Nat.xor t 7

/-- Group of cell `(i,a)`: its tag and the coset `<h(t), i>`. -/
def grp8 (i a : Fin 8) : Nat × Nat :=
  (tag8 i a, wt3 (Nat.land (hyp8 (tag8 i a)) i.val) % 2)

/-- Layout 2 iff `wt(t) > 1`. -/
def lay8 (g : Nat × Nat) : Bool := decide (1 < wt3 g.1)

/-- Exponent `i^T U a` with `U` upper-triangular all-ones. -/
def expo8 (i a : Fin 8) : Nat :=
  (i.val % 2) * wt3 a.val + (i.val / 2 % 2) * (a.val / 2 % 2 + a.val / 4 % 2) +
    (i.val / 4 % 2) * (a.val / 4 % 2)

def sgn8 (i a : Fin 8) : Int := if expo8 i a % 2 = 0 then 1 else -1

/-- The closed-form crossing design `D(8,8,4)`. -/
def switch8Design : Design (Fin 8) (Fin 8) (Nat × Nat) where
  grp := grp8
  lay2 := lay8
  sgn := sgn8
  sgn_sq := by decide
  row_inj := by decide
  col_inj := by decide
  cross := by decide

/-- List of all `8` elements of `Fin 8`. -/
def allFin8 : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]

/-- The 16 groups `(t, coset)`. -/
def groups8 : List (Nat × Nat) :=
  [(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1),(4,0),(4,1),(5,0),(5,1),(6,0),(6,1),(7,0),(7,1)]

theorem groups8_nodup : groups8.Nodup := by decide

theorem groups8_complete : ∀ i a : Fin 8, grp8 i a ∈ groups8 := by decide

/-- Exact eight-symbol switch with `r = 16` integer rank-one terms, unit denominators. -/
theorem switch8_exact (i j a b : Fin 8) :
    sumZ groups8 (fun g => switch8Design.term g i j a b) = kron i j * kron a b :=
  design_switch_exact switch8Design groups8 groups8_nodup groups8_complete i j a b

/-- Every group has exactly 4 cells, one per row of its coset. -/
theorem switch8_group_size : ∀ g ∈ groups8,
    sumZ allFin8 (fun i => sumZ allFin8 (fun a => if grp8 i a = g then 1 else 0)) = 4 := by
  decide

/-- Eight groups per layout. -/
theorem switch8_layout_balance :
    (groups8.filter lay8).length = 8 ∧ (groups8.filter (fun g => !lay8 g)).length = 8 := by
  decide

/-- Off-target absolute mass of the 16 terms at one tensor cell, in closed form: a term is
non-zero at `(i,j,a,b)` iff its group contains both of its cells there. -/
def switch8OffTargetMass (i j a b : Fin 8) : Int :=
  if i = j ∧ a = b then 0
  else (if grp8 i a = grp8 j b ∧ lay8 (grp8 i a) = false then 1 else 0) +
       (if grp8 i b = grp8 j a ∧ lay8 (grp8 i b) = true then 1 else 0)

/-- The closed form is the summed absolute value of the 16 terms. -/
theorem switch8_off_target_mass_eq (i j a b : Fin 8) :
    (if i = j ∧ a = b then 0
      else sumZ groups8 (fun g => (Int.natAbs (switch8Design.term g i j a b) : Int))) =
    switch8OffTargetMass i j a b := by
  revert i j a b
  decide

/-- Exact off-target cancellation mass of the closed-form eight-symbol switch:
`2 C = 192`, so `C = 96 = 16 * C(4,2)`, the lower bound `(64^2/16 - 64)/2`. -/
theorem switch8_cancellation_mass :
    sumZ allFin8 (fun i =>
      sumZ allFin8 (fun j =>
        sumZ allFin8 (fun a =>
          sumZ allFin8 (fun b => switch8OffTargetMass i j a b)))) = 192 := by
  decide

#print axioms design_switch_exact
#print axioms pairs_le_opposite_groups
#print axioms exterior_switch_exact
#print axioms switch8_exact
#print axioms switch8_group_size
#print axioms switch8_layout_balance
#print axioms switch8_off_target_mass_eq
#print axioms switch8_cancellation_mass

end Crossing
