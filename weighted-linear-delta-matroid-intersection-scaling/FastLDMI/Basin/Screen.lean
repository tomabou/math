import FastLDMI.Basin.Frame

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Basin
open Arms Polar Gale Coast Arms.TJ Shoal
open Dag TF Loom
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t u H δ : Finset V}
    {f g x y : V → K} {A Y : Site V K} {P : List (Site V K)}
    {p : V} {l r : List V} {k n a j c : ℕ} {d : Axis V}
    {N : List (Block V K)} {o : Many.Extended.Reply V K}
    {F : TF.Book V K n} {j₀ : Fin n → V}
    {M L R : List (TF.Band (Fin a) V K)} {X : TF.Band (Fin a) V K}
    {v : Fin a → V → K} {u₀ : Fin a → Finset V}
    {C : Board (Fin a) K} {T : List (Fin a × Fin a)}
    {i i' : Fin a}

variable [DecidableEq K]

variable {w : Fit h q B A p H δ m l r k c N t o F j₀ v u₀ M}


omit [DecidableEq K] in
theorem front (h : Screen B f v M C) (p : V) (d : Wave.Column (Seat a) K) :
    Screen B f (place p v) (M.map band) (base C d) := by
  have t (L X R) (e : M.map band = L ++ X :: R) :
      ∃ P Y Q, M = P ++ Y :: Q ∧ L = P.map band ∧ X = band Y := by
    obtain ⟨P,Q,b,rfl,n⟩ := List.map_eq_append_iff.mp e
    obtain ⟨Y,U,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp n
    exact ⟨_,_,_,b,rfl,rfl⟩
  constructor
  · intro L X R y j r
    obtain ⟨P,Y,Q,m,rfl,rfl⟩ := t L X R y
    obtain ⟨i,u,rfl⟩ := (full Y _).mp r
    simp only [base,place,at_seat,h.line _ _ _ m _ u]
  · intro L X R y j r Z n k e
    obtain ⟨P,Y,Q,m,rfl,rfl⟩ := t L X R y
    obtain ⟨i,u,rfl⟩ := (full Y _).mp r
    obtain ⟨U,b,rfl⟩ := List.mem_map.mp n
    obtain ⟨l,g,rfl⟩ := (via U _).mp e
    simp only [base,place,at_seat,band,h.prior _ _ _ m _ u _ b _ g]
  intro L X R y j r k e
  obtain ⟨P,Y,Q,m,rfl,rfl⟩ := t L X R y
  obtain ⟨i,u,rfl⟩ := (full Y _).mp r
  rcases split k with ⟨l,rfl⟩|rfl|rfl
  · simp only [base,at_seat] at e
    obtain ⟨U,b,g⟩ := h.sparse _ _ _ m _ u _ e
    exact ⟨_,List.mem_map_of_mem b,(via _ _).mpr ⟨_,g,rfl⟩⟩
  · simp [base] at e
  simp [base] at e

namespace Fit
include w
theorem shell : Mist.Shell B A p (M.map band) (place p v) (close a B A (flat N) p)
    (hub a) (gap a) := by
  refine ⟨fun i => Nat.le_of_lt_succ i.isLt,hub_lt _,?_,?_,at_hub ..,at_gap ..,
    front w.grid.toScreen _ _,?_,?_⟩
  · intro Y n i u
    obtain ⟨X,_,rfl⟩ := List.mem_map.mp n
    obtain ⟨i,_,rfl⟩ := (full X _).mp u
    exact seat_lt _
  · intro i h g
    rcases split i with ⟨j,rfl⟩|k|k
    · obtain ⟨Y,a,b⟩ := w.links.all j
      exact ⟨_,List.mem_map_of_mem a,(full _ _).mpr ⟨_,b,rfl⟩⟩
    · contradiction
    contradiction
  · simp only [close,base,at_hub]
    exact Basin.echo (w.links.table _) w.links.all _ _ _
  simp [close,base]

theorem diagram : Atoll.Diagram B A p (M.map band) F (place p v)
    (close a B A (flat N) p) (lights (close a B A (flat N) p))
    (hub a) (gap a) (cols a B A (flat N) F) :=
  Mist.build (r₀:=w.panel) (u₁:=w.shell)
    (fun _ => Basin.echo (w.links.table _) w.links.all _ _ _)

end Fit


end
end FastLDMI.Basin
