import NR15.Tier.Outside

/-! Building the two exterior-row passes for a sparse list of actual
greedy labels. The semantic order may be coarser than the numerical
priorities used by the program.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53 NR15.Tier.Stream Sparse Trim Matrix Sum

variable {F : Type}
def tips (x : Input F) (a : Mem ℕ) (u : Mem Bool) (c : Ids) (n : ℕ)
    (L : Mem Ids) (b : Bool) :=
  tab 0 n (fun i => outside x a (markedAxes c) (extra (limit x) u (L i)) b)

abbrev Palette := Ids × Mem ℕ × Mem ℕ

variable {W : Type} [Field F] {x : Input F} {a : Mem ℕ}
  {leg : Y x → B x ⊕ W} {z : B x ⊕ W → ℕ}
  {K : Matrix (B x) W F} {f : B x ⊕ W → F}
  {n : ℕ} {L : Mem Ids}

def palette (x : Input F) (a : Mem ℕ) (n : ℕ) (L : Mem Ids) : Palette :=
  let v := collect (limit x) false L n
  let c := center x a v.1
  (c,tips x a v.2 c n L true,tips x a v.2 c n L false)

variable (p : Represents x K f leg (locY x)) (t : Numbers x leg z a)
  {u : Mem Bool} {c : Ids} (s : Stars x leg)

omit [Field F] in
theorem tip_eq (x : Input F) (a : Mem ℕ) (u : Mem Bool) (c : Ids) (L : Mem Ids)
    (b : Bool) (i : Fin n) :
    tips x a u c n L b i.val = outside x a (markedAxes c) (extra (limit x) u (L i)) b :=
  tab_in _ _ i.isLt

include p t in
omit [Field F] in
theorem tip_real {b : Bool} {i : Fin n} (r : tips x a u c n L b i.val ≠ 0) :
    ∃ j : Fin (count x), extra (limit x) u (L i) = black x+j.val ∧
      tips x a u c n L b i.val = placeNo z (leg (j,b)) ∧
      ¬ Center c (placeNo z (leg (j,b))) := by
  rw [tip_eq] at r ⊢
  exact outside_real p t r

include p t s in
omit [Field F] in
theorem tips_compatible (i j : Fin n) (r : tips x a u c n L true i.val ≠ 0) :
    tips x a u c n L true i.val ≠ tips x a u c n L false j.val ∧
      (tips x a u c n L true i.val = tips x a u c n L true j.val →
        tips x a u c n L false i.val = tips x a u c n L false j.val) := by
  obtain ⟨k,e,v,_⟩ := tip_real p t (i := i) r
  constructor
  · intro g
    obtain ⟨l,_,w,_⟩ := tip_real p t (i := j) (g ▸ r)
    have m : placeNo z (leg (k,true)) = placeNo z (leg (l,false)) := (v.symm.trans g).trans w
    exact s.separate k l (t.inj (Nat.add_right_cancel m))
  · intro g
    obtain ⟨l,d,w,_⟩ := tip_real p t (i := j) (g ▸ r)
    have m : placeNo z (leg (k,true)) = placeNo z (leg (l,true)) := (v.symm.trans g).trans w
    have b := s.branch k l (t.inj (Nat.add_right_cancel m))
    rw [tip_eq,tip_eq,e,d,outside_eq p t,outside_eq p t,b]

variable [Fintype W] [DecidableEq W]

include p t in
theorem supported (i : Fin n) (k : B x ⊕ W)
    (r : wanted K f leg (labels x n L i) k ≠ 0) :
    let v := palette x a n L
    Center v.1 (placeNo z k) ∨ placeNo z k = v.2.1 i.val ∨ placeNo z k = v.2.2 i.val := by
  let g := collect (limit x) false L n
  let c := center x a g.1
  change Center c _ ∨ _ = tips x a g.2 c n L true i.val ∨ _ = tips x a g.2 c n L false i.val
  cases k with
  | inl k => exact Or.inl (center_black t g.1 k)
  | inr k =>
    by_cases h : Center c (placeNo z (inr k))
    · exact Or.inl h
    right
    obtain ⟨j,v,b,e⟩ := white_occurs r
    have no : g.2 (candidatePair x j).val ≠ true := by
      intro d
      have f := center_candidate p t (collect_valid _ _ _ _) j b d
      rw [e] at f
      exact h f
    have z₀ := extra_of_hit (core_covers (N := (limit x)) (L := L) i.isLt)
      (Finset.mem_sdiff.mpr ⟨v,fun t => no ((mem_ids _ _).mp t)⟩)
    change extra (limit x) g.2 (L i.val) = black x+j.val at z₀
    cases b
    · right
      rw [tip_eq,z₀,outside_eq p t,e,ite_eq_right h]
    · left
      rw [tip_eq,z₀,outside_eq p t,e,ite_eq_right h]

variable [DecidableEq F] {key : Labels x → ℤ}
  (greed : ∀ i, labels x n L i ∈ greedy F (family K f leg) key)

include p t s greed in
theorem shaped (pos : 0 < black x) :
    let v := palette x a n L
    Shape n (evaluated x n L a) v.2.1 v.2.2 (placeNo z) v.1 := by
  let g := collect (limit x) false L n
  let c := center x a g.1
  refine ⟨fun _ _ h => t.inj (Nat.add_right_cancel h),fun _ => Nat.succ_ne_zero _,
    center_real p t (collect_valid _ _ _ _) pos,?_,?_,?_,?_,?_⟩
  · intro i r
    obtain ⟨j,_,e,h⟩ := tip_real p t (b := true) (i := i) (u := g.2) (c := c) (L := L) r
    exact ⟨⟨_,e.symm⟩,by rw [← e] at h; exact h⟩
  · intro i r
    obtain ⟨j,_,e,h⟩ := tip_real p t (b := false) (i := i) (u := g.2) (c := c) (L := L) r
    exact ⟨⟨_,e.symm⟩,by rw [← e] at h; exact h⟩
  · exact fun i j r => (tips_compatible p t s (u := g.2) (c := c) (L := L) i j r).1
  · exact fun i j r => (tips_compatible p t s (u := g.2) (c := c) (L := L) i j r).2
  · intro i k r
    obtain ⟨d,_,e⟩ := evaluated_realized p t greed (pos.trans_le (Nat.le_add_right ..)) i
    apply supported p t i k
    intro nil
    exact r ((congrFun e k).trans (by simp [nil]))

end NR15.Tier.Builder
