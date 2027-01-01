import FastLDMI.Weir.Slice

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


variable {v₀ : Barrier (weave z a L M).entries r J}
include v₀

theorem front : Barrier L.entries r J := by
  refine ⟨fun _ d => v₀.outside _ (Weir.any.mpr (.inl d)),?_,?_⟩
  · intro P e R y i k x h
    obtain ⟨j,t⟩ := v₀.down (P.map (extend a)) (extend a e)
      (R.map (extend a) ++ M.entries)
      (by simp [weave,y]) i k x h
    exact ⟨quiet.mp j,t⟩
  intro P e R y i k x h t n
  exact v₀.up (P.map (extend a)) (extend a e) (R.map (extend a) ++ M.entries)
    (by simp [weave,y]) i k x (quiet.mpr h) t n

namespace Bridge
include w h k

theorem back : Barrier M.entries r J := by
  refine ⟨fun _ d => v₀.outside _ (Weir.any.mpr (.inr d)),?_,?_⟩
  · intro P e R y i k x h
    obtain ⟨j,t⟩ := v₀.down (L.entries.map (extend a) ++ P) e R
      (by simp [weave,y]) i k x h
    exact ⟨(hush_append.mp j).2,t⟩
  intro P e R y i b x m n z'
  obtain ⟨j,t'⟩ := part (k:=k) y x
  have g : C.embed i ∈ t := (k.named i (occurs.mk y b)).2.2.2
  exact v₀.up (L.entries.map (extend a) ++ P) e R
    (by simp [weave,y]) i b (restrict C t x)
    (hush_append.mpr ⟨w.silence (h:=h) x,j.mpr m⟩) (t'.trans n) (by rw [restrict,if_pos g];exact z')

theorem line : Jet.Line C.slots C.price r J (weave z a L M).rods := by
  cases z with
  | false => exact k.line _ _ (w.back (v₀:=v₀) (h:=h) (k:=k))
  | true => exact h.line _ _ (front (v₀:=v₀))

end Bridge


end
end FastLDMI.Weir
