import FastLDMI.Weir.Names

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


namespace Bridge
include w h k j₀

theorem correct : Correct C (full s f p) (weave z a L M) := by
  refine ⟨w.useful (h:=h) (k:=k),?_,?_,fun _ => w.silent (h:=h) (k:=k),fun _ _ => w.best (h:=h) (k:=k) (j₀:=j₀),
    fun _ => w.names (h:=h) (k:=k),fun _ _ _ t _ y _ => w.order (h:=h) (k:=k) t y,
    fun _ _ _ t _ x _ d _ y g _ => w.pass (h:=h) (k:=k) t x d y g,
    fun _ t _ => w.ordinary (h:=h) (k:=k) t,fun _ y _ => w.hides (h:=h) (k:=k) y,fun _ => w.free (h:=h) (k:=k),
    fun _ _ g => w.line (h:=h) (k:=k) (v₀:=g),?_⟩
  · intro e d i y
    rcases List.mem_append.mp d with d|d
    · obtain ⟨v,t,rfl⟩ := List.mem_map.mp d
      exact w.head (h.within _ t i y)
    exact w.tail (k.within _ d i y)
  · intro e d
    rcases List.mem_append.mp d with d|d
    · obtain ⟨v,t,rfl⟩ := List.mem_map.mp d
      exact h.hue v t
    exact k.hue _ d
  intro d
  cases z with
  | true => exact h.idle (d.mono_left w.head)
  | false => exact k.idle (d.mono_left w.tail)

end Bridge

def empty (U V K : Type) [Field K] : Ledger U V K := ⟨[],[],0⟩

theorem empty_correct (p : V) (d : ∀ i ∈ s, f i = 0) :
    Correct C (full s f p) (empty U V K) := by
  refine ⟨?_,?_,?_,fun _ _ q => q.nonzero d,?_,?_,?_,?_,?_,?_,?_,fun _ _ _ => no_line _ _,
    fun _ => ⟨rfl,rfl⟩⟩ <;>
      simp [empty,occurs,First,Useful]


end
end FastLDMI.Weir
