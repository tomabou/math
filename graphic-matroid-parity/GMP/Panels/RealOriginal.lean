import GMP.Panels.RealTrial

/-!
# Converting both types of winners to original scan positions

Unlike the expansion used to certify a deletion, trials use the
original coordinates. Permission of their support follows from
visibility for a cofactor and common membership for a virtual unit.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

namespace Scene

variable {h} (P : h.Scene) {e f : h.Badge}

open Commit

def admits (r : Row n m) (d : h.Draft) (C : SignalSpace n m) : Prop :=
  ∀ q, h.mass C q ≠ 0 →
    h.copy d.group d.step q ∧ P.on (h.loc d.group d.step (second r) q)

theorem permitted_mass (U : P.Permission) (live : P.on r) (high : 3 ≤ (h.word r).kind)
    (read : h.unpack r = some (.inr d)) (f : Bool) :
    P.admits r d (h.encoding d.group d.key f) := by
  obtain ⟨J,j,⟨q,copy,a,t⟩⟩ := h.shell_at high
  have eq := (congrArg h.unpack a).symm.trans (h.loc_read t copy)
  obtain rfl := Sum.inr.inj (Option.some.inj (read.symm.trans eq))
  have on : P.available J j (second r) q := Eq.mpr (congrArg P.on a) live
  rintro (_ | y) nz
  · refine ⟨trivial,?_⟩
    cases q with
    | none => exact on
    | some x => exact U.zero _ _ _ t x copy on
  have e := h.named_mass nz
  rcases q with _|x
  · cases f <;> exact (e.1 rfl).elim
  cases f
  · have near := h.basis_ok.share x y e.1
    exact ⟨near.scanned copy,U.region _ _ _ t x y copy on near⟩
  exact U.projection t copy on nz

theorem map_peer (live : P.on r) (read : h.unpack r = some (.inr d))
    (mem : w ∈ P.peers r) :
    h.copy d.group d.step (h.keyAt w) ∧ h.loc d.group d.step (second r) (h.keyAt w) = w := by
  obtain ⟨q,valid,rfl⟩ := P.peers_up live read mem
  rw [h.key_loc (h.ready read) valid]
  exact ⟨valid,rfl⟩

theorem trial_sum (live : P.on r) (read : h.unpack r = some (.inr d))
    (allowed : P.admits r d C) (b : Bool) (i : h.Badge) :
    ∑ w ∈ P.peers r, h.mass C (h.keyAt w) * P.trial b w i =
      ∑ q, h.mass C q * P.against b r i (h.outlet d.group d.step (symbol q)) := by
  apply sum_bij_ne_zero (fun w _ _ => h.keyAt w) (fun _ _ _ => mem_univ _)
  · intro z hz _ w hw _ key
    have a := (P.map_peer live read hz).2
    rw [key,(P.map_peer live read hw).2] at a
    exact a.symm
  · intro q _ nz
    obtain ⟨ok,on⟩ := allowed q (left_ne_zero_of_mul nz)
    refine ⟨_,P.peers_add live read ok on,?_,h.key_loc (h.ready read) ok⟩
    rw [h.key_loc (h.ready read) ok,P.trial_slot live read ok on]
    exact nz
  intro w mem _
  obtain ⟨q,valid,rfl⟩ := P.peers_up live read mem
  rw [h.key_loc (h.ready read) valid,P.trial_slot live read valid ((P.peers_mem live).mp mem).2]

end Scene
end GMP.Panels.FrozenChart
