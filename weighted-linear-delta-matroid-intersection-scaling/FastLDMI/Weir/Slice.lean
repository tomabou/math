import FastLDMI.Weir.Pieces

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Weir
open Global.Finder Arms Polar Gale Coast Shoal Crag Reef Ford
noncomputable section

variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {i j : U} {x y : U → K} {g f : V → K} {v : V} {s t d a : Finset V}
    {A X Y : Site V K} {c N b n b' n' : ℕ} {z : Bool} {p : V}
    {C : Context U V K} {L M : Ledger U V K} {P Z R : List (Ink U V K)}
    {e u : Ink U V K} {T W : Folio U V K}
    {J : List U} {r : Record U K}

variable {w : Bridge C s f A t z} {j₀ : Tail C f A t a}
    {h : Correct C A L} {k : Correct C (full t f p) M}


def restrict (C : Context U V K) (t : Finset V) (x : U → K) (i : U) :=
  if C.embed i ∈ t then x i else 0

namespace Bridge
include w h

theorem silence (x : U → K) :
    Hush (act (restrict C t x)) (L.entries.map (extend a)) := by
  rw [quiet]
  intro e k
  apply sum_eq_zero
  intro i _
  by_cases q : e.vec i = 0
  · exact mul_eq_zero_of_right _ q
  exact mul_eq_zero_of_left
    (if_neg (disjoint_left.mp w.split.disjoint (h.within e k i q))) _

omit w h
include k

theorem kept (q : e ∈ M.entries) (x : U → K) :
    act (restrict C t x) e = act x e := by
  apply sum_congr rfl
  intro i _
  by_cases y : e.vec i = 0
  · simp [y]
  rw [restrict,if_pos (show C.embed i ∈ t from k.within _ q i y)]

theorem part (g : M.entries = P ++ e :: R) (x : U → K) :
    (Hush (act (restrict C t x)) P ↔ Hush (act x) P) ∧
    act (restrict C t x) e = act x e := by
  refine ⟨?_,kept (k:=k) (by rw [g];simp) _⟩
  unfold Hush
  apply forall_congr'
  intro i
  apply forall_congr'
  intro d
  rw [kept (k:=k) (by rw [g];exact List.mem_append_left _ d)]

include w h
theorem useful : Useful (fun _ => True) act (weave z a L M).entries := by
  intro P e R b
  rcases Weir.split b with ⟨Q,v,T,y,rfl,rfl,rfl⟩|⟨Q,y,rfl⟩
  · obtain ⟨x,_,d,t⟩ := h.useful _ _ _ y
    exact ⟨x,trivial,quiet.mpr d,t⟩
  obtain ⟨x,_,d,t⟩ := k.useful _ _ _ y
  obtain ⟨v,f⟩ := part (k:=k) y x
  exact ⟨_,trivial,hush_append.mpr ⟨w.silence (h:=h) x,v.mpr d⟩,mt (f.symm.trans ·) t⟩

end Bridge


end
end FastLDMI.Weir
