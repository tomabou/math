import FastLDMI.Blocking.Cards

/-! The address table determines the entire local program. -/
namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}

variable [Field K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}
variable {u : Family T I R K}

open Layers

variable {U : Type} [DecidableEq U] [Fintype U] {B : Stock T I R K}
  {q : Layout T I R K U} {i' j' : U} {k : ℕ} {c : V T I R} {h : ℤ}


abbrev prices (q : Layout T I R K U) (F : Frozen T I R K) (d : ℕ)
    (H : Finset (V T I R)) (h : ℤ) := Layout.grade q (2*F.atCut d H) h (base F d)


namespace Indexed
variable (r : Indexed F d P H B q)
include r


omit r [Fintype T] [Fintype R] [DecidableEq U] in
theorem sources (a : i' ∈ (rungs F d P H B q).sources) (x : V T I R) :
    q.defined (Layout.key q x i') .source i' := by
  obtain ⟨c,h⟩ := Deck.src_iff.mp a
  unfold Deck.defined at h
  simp [Layout.key,Deck.defined,h]

omit [Fintype R] [DecidableEq U] in
theorem relabel (x : V T I R) :
    Relabel (rungs F d P H B q).sources (dais H univ) (Layout.key q x) where
  mem := fun _ a => r.src (sources a x)
  inj := by
    intro i j a b w
    have m := r.origin.mpr (sources a x)
    rw [w,r.origin.mpr (sources b x)] at m
    exact (Option.some.inj m).symm
  onto := by
    intro c a
    obtain ⟨i,m⟩ := r.complete a
    refine ⟨_,Deck.src_iff.mpr ⟨_,m⟩,?_⟩
    unfold Deck.defined at m
    simp [Layout.key,m]

theorem blueprint (f : Focus M F d P H) (t : Truth M F d P u) (a : Ready F d P u B)
    (p : Bottom F d H h) (x : V T I R) :
    Blueprint M F d P H u B (rungs F d P H B q) q.mate (prices q F d H h)
      h (Layout.key q x) (Layout.copy q) (Layout.claim q) where
  toPins := r.pins
  focus := f
  truth := t
  stock := a
  bottom := p
  align := rfl
  depth := fun _ _ => rfl
  origin := r.relabel x
  inherited := by
    intro c _ i m
    change q.origin c = some i ↔ _
    rw [r.origin]
    exact ⟨fun h => (Deck.same (sources m x) h).1,fun e => e ▸ sources m x⟩
  source := by
    intro i m
    have u := sources m x
    unfold Deck.defined at u
    rw [prices,Layout.grade,Layout.copy,u]
    exact ⟨rfl,rfl⟩
  mute := fun _ m => Layout.mute m
  balance := fun _ m => r.balanced _ _ _ m
  entrance := by
    intro c k s
    have v := r.whereX s
    unfold Deck.defined at v
    change q.read ((rungs F d P H B q).atStep c k) = _ at v
    rw [prices,Layout.grade,Layout.copy,Layout.key,v]
    change _ ∧ (k ≠ 0 ∨ q.origin c ≠ none → _) ∧ (¬ (k ≠ 0 ∨ q.origin c ≠ none) → _)
    refine ⟨rfl,?_,?_⟩
    · intro z
      simpa only using if_neg (show ¬(k = 0 ∧ q.origin c = none) by tauto)
    intro z
    exact ⟨rfl,if_pos (by tauto)⟩
  exit := by
    intro c k s y t
    obtain ⟨e,b⟩ := r.leaving s t
    have w := (r.exit b).2.2
    unfold Deck.defined at b
    rw [prices,Layout.grade,Layout.key,Layout.copy,Layout.claim,Layout.items,b]
    refine ⟨rfl,rfl,?_⟩
    rcases w with rfl|⟨z,rfl,k⟩
    · exact .inl rfl
    exact .inr ⟨_,k,rfl,rfl,rfl⟩
  full := by
    intro c m e a
    obtain ⟨i,b⟩ := r.offer m e a
    refine ⟨_,Deck.pick b,?_⟩
    unfold Deck.defined at b
    rw [Layout.copy,b]
  gaps := r.gaps

omit [DecidableEq U] [Fintype U] in
theorem items_unique (i : U) (t : Truth M F d P u) (a : Ready F d P u B) :
    (Layout.items q i).Nodup := by
  unfold Layout.items
  split
  · rename_i c k z h
    obtain ⟨w,_,j⟩ := r.exit h
    rcases j with e|⟨p,b,m⟩
    · contradiction
    cases b
    exact ((a.atBlock t.toRows w).valid _ m).unique
  exact List.nodup_nil

end Indexed
end
end FastLDMI.Blocking.Regions
