import Rank2.Forest.Midpoint

/-!
# Assigning the two children
The second child uses the freshly aligned left endpoint as its
origin. Its returned proposal can be rebased at the old left endpoint
using the parent support.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Secant
open Internal Circuit Duo Component Palette

variable {m h : ℕ} {I J T K : Type} [Fintype I] [Online.Address I] [Field K]
    {N : Node m I} {f : I → Bool} {g : Gauge K}
    {P Q R S : Palette m J T K} {c : J} {x y u t : Fin m → K}

theorem StableAt.left (f : I → Bool) (h : StableAt N c P) : StableAt (N.left f) c P :=
  ⟨fun _ hi => h.live _ (N.left_in f _ hi),fun i => h.oriented i⟩

theorem StableAt.right (f : I → Bool) (h : StableAt N c P) : StableAt (N.right f) c P :=
  ⟨fun _ hi => h.live _ (N.right_in f _ hi),fun i => h.oriented i⟩

theorem Midway.left (hm : Midway N g h c P x Q y R u S t) (hd : Diff N c P x Q y)
    (hf : ∀ i, f i = true ↔ Distinct c (N.edge i) P R) :
    Diff (N.left f) c P x R u := by
  refine ⟨?_,hd.left.left f,hm.keep.left f,hm.first,hm.low,fun i => (hf i).mp i.property⟩
  intro i j hj
  exact Apart.symm (fun k hk => hd.apart i |>.symm k ((bisect N.axes).first k hk)) j hj

theorem Midway.right (hm : Midway N g h c P x Q y R u S t) (hd : Diff N c P x Q y)
    (hf : ∀ i, f i = true ↔ Distinct c (N.edge i) P R) :
    Diff (N.right f) c R u S t := by
  refine ⟨?_,hm.keep.right f,hm.keep'.right f,
    hm.first.symm.trans (hd.alignment.trans hm.second),hm.high,?_⟩
  · intro i j hj
    exact Apart.symm (fun k hk => hd.apart i |>.symm k ((bisect N.axes).last k hk)) j hj
  · intro i hi
    have he : Similar (N.edge i).tree P.C R.C (probe P c) (probe R c) :=
      not_not.mp (fun he => i.property ((hf i).mpr he))
    exact hm.distinct i (he.trans hi)

def recombine (f : I → Bool) (l : {i // f i = true} → Signal m)
    (r : {i // ¬f i = true} → Signal m) (i : I) : Signal m :=
  if h : f i = true then l ⟨i,h⟩ else r ⟨i,h⟩

variable {l : {i // f i = true} → Signal m} {r : {i // ¬f i = true} → Signal m}

omit [Fintype I] [Online.Address I] in
theorem valid_both (hl : ∀ i, Signal.valid (N.left f) i (l i))
    (hr : ∀ i, Signal.valid (N.right f) i (r i)) :
    ∀ i, Signal.valid N i (recombine f l r i) := by
  intro i
  rw [recombine]
  split
  · next hi =>
    obtain ⟨ha,hb⟩ := hl ⟨i,hi⟩
    exact ⟨ha,(bisect N.axes).first _ hb⟩
  · next hi =>
    obtain ⟨ha,hb⟩ := hr ⟨i,hi⟩
    exact ⟨ha,(bisect N.axes).last _ hb⟩

theorem clear_both (h : Clear P.read (ruleList c l ++ ruleList c r)) :
    Clear P.read (ruleList c (recombine f l r)) := by
  rw [clear_append,rules_clear,rules_clear] at h
  rw [rules_clear]
  intro i
  rw [recombine]
  split
  · next hi => exact h.1 ⟨i,hi⟩
  · next hi => exact h.2 ⟨i,hi⟩

variable {L : Capacity} {z : Fin m → K}

theorem answer_both (hl : ∀ i, Signal.valid (N.left f) i (l i))
    (hr : ∀ i, Signal.valid (N.right f) i (r i))
    (ho : Offer g L.point P x N.area (ruleList c l ++ ruleList c r) z) :
    Answer N g L c P x (recombine f l r) z := by
  obtain ⟨U,hU,he⟩ := ho.endpoint
  exact ⟨valid_both hl hr,ho.bounded,ho.scope,U,hU,clear_both he⟩

end Rank2.Forest.Secant
