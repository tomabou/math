import NR15.Tier.StarAxes

/-!
Every nonzero white entry comes from a selected candidate, including
when the odd word used repeated copies. Find the unique possible
candidate outside the core by a sparse scan.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53 NR15.Tier.Stream Sparse Trim Matrix Sum Ordinary Finset
open scoped Classical
variable {F W : Type} [Field F] {x : Input F} {a : Mem ℕ}
  {leg : Y x → B x ⊕ W} {z : B x ⊕ W → ℕ}
  {K : Matrix (B x) W F} {f : B x ⊕ W → F}

theorem white_occurs [Fintype W] [DecidableEq W] {T : Labels x} {k : W}
    (r : wanted K f leg T (inr k) ≠ 0) :
    ∃ j : Fin (count x), candidatePair x j ∈ T ∧ ∃ b, leg (j,b) = inr k := by
  let v := lineVec K f leg T
  let t := tag (oldSet T) (white x = true) (leg ∘ indexLeg T)
  unfold wanted at r
  rw [Function.comp_apply,family,report,LinearMap.comp_apply,uncopy_diagram] at r
  change gather F t (v ∘ inr) (inr (some k)) ≠ 0 at r
  have e : inr (some k) ∈ Set.range t := by
    by_contra e
    exact r (gather_miss e _)
  obtain ⟨(⟨j,c⟩|⟨_,c⟩|⟨j,c⟩),e⟩ := e
  · cases c <;> simp [t,tag] at e
  · cases c <;> simp [t,tag] at e
  · refine ⟨j.val,j.property,c,?_⟩
    change Ordinary.raw (leg (j.val,c)) = inr (some k) at e
    cases u : leg (j.val,c) with
    | inl b => simp [u,Ordinary.raw] at e
    | inr w => simp [u,Ordinary.raw] at e; rw [e]

def extra (N : ℕ) (u : Mem Bool) (l : Ids) :=
  NR53.scan N (fun j s => if l.2 j < N then if u (l.2 j) then s else l.2 j else s) l.1

variable {N : ℕ} {l : Ids} {u : Mem Bool} {k : Fin N}

theorem extra_of_hit (h : (touched N l \ ids N u).card ≤ 1)
    (r : k ∈ touched N l \ ids N u) : extra N u l = k.val := by
  rcases l with ⟨n,l⟩
  induction n with
  | zero => simp [mem_touch] at r
  | succ n ih =>
    have small : (touched N (n,l) \ ids N u).card ≤ 1 := by
      apply le_trans _ h
      apply card_le_card
      apply sdiff_subset_sdiff _ (Finset.Subset.refl _)
      intro j hj
      obtain ⟨i,v,e⟩ := mem_touch.mp hj
      exact mem_touch.mpr ⟨i,Nat.lt_succ_of_lt v,e⟩
    change (if l n < N then if u (l n) then extra N u (n,l) else l n
      else extra N u (n,l)) = k.val
    obtain ⟨p,q⟩ := mem_sdiff.mp r
    obtain ⟨j,v,e⟩ := mem_touch.mp p
    change j < n+1 at v
    split
    next a =>
      split
      next b =>
        have ne : j ≠ n := by
          intro t
          subst j
          exact q ((mem_ids _ _).mpr (e ▸ b))
        exact ih small (mem_sdiff.mpr ⟨mem_touch.mpr ⟨j,by dsimp; omega,e⟩,q⟩)
      next b =>
        have p : (⟨l n,a⟩ : Fin N) ∈ touched N (n+1,l) \ ids N u := by
          exact mem_sdiff.mpr ⟨mem_touch.mpr ⟨n,Nat.lt_succ_self _,rfl⟩,fun g =>
            b ((mem_ids _ _).mp g)⟩
        exact congrArg Fin.val (card_le_one.mp h _ p _ r)
    next a =>
      have ne : j ≠ n := by intro t; subst j; exact a (e.trans_lt k.isLt)
      exact ih small (mem_sdiff.mpr ⟨mem_touch.mpr ⟨j,by dsimp; omega,e⟩,q⟩)

def outside (x : Input F) (a : Mem ℕ) (v : Mem Bool) (d : ℕ) (b : Bool) :=
  if d < black x then 0 else if d < limit x then
    let k := axisNo x a (2*(d - black x)+b.toNat)
    if v k then 0 else k
  else 0

variable (p : Represents x K f leg (locY x)) (t : Numbers x leg z a)

include p t in
omit [Field F] in
theorem outside_eq (c : Ids) (j : Fin (count x)) (b : Bool) :
    outside x a (markedAxes c) (black x+j.val) b =
      if Center c (placeNo z (leg (j,b))) then 0 else placeNo z (leg (j,b)) := by
  have h : black x+j.val < limit x := Nat.add_lt_add_left j.isLt _
  simp only [outside,not_lt.mpr (Nat.le_add_right _ _),ite_false,h,ite_true,
    Nat.add_sub_cancel_left]
  change (if markedAxes c (axisNo x a (locY x (j,b))) then 0
      else axisNo x a (locY x (j,b))) = _
  simp only [axisNo_eq p t,markedAxes_iff]

include p t in
omit [Field F] in
theorem outside_real {c : Ids} {d : ℕ} {b : Bool}
    (r : outside x a (markedAxes c) d b ≠ 0) :
    ∃ j : Fin (count x), d = black x + j.val ∧
      outside x a (markedAxes c) d b = placeNo z (leg (j,b)) ∧
      ¬ Center c (placeNo z (leg (j,b))) := by
  have k : black x ≤ d := by by_contra! g; simp [outside,g] at r
  have l : d < limit x := by by_contra g; simp [outside,g,not_lt.mpr k] at r
  let j : Fin (count x) := ⟨d-black x,by unfold limit at l; omega⟩
  have e : d = black x+j.val := Nat.add_sub_of_le k |>.symm
  refine ⟨j,e,?_⟩
  rw [e,outside_eq p t] at r ⊢
  split at r
  · contradiction
  next h => exact ⟨ite_eq_right h,h⟩

end NR15.Tier.Builder
