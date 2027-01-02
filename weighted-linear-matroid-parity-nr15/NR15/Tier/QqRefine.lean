import NR15.Tier.QpPrune
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)} {c : Upper (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

namespace Fast
variable {u : Supply F} {k l t p : ℕ} {a b : Fin n}
  {w x y z : Fin u.1.2.1}

open Recovery.Book Recovery.Book.Double
open Packing.Routes

variable {q : Schedule n u k} {β : Recovery.Book F} {Y : Fin u.1.2.1 → Mem Selector}

variable {L D : Set (Fin n)} {Q R : Tagged F (Fin n) (Fin n)}
  {Θ : Fin n → Tagged F (Fin n) (Fin n)} {d : Option (Fin u.1.2.1)}
  {d₀ : Fin n → Option (Fin u.1.2.1)} {part : Rescan.Period.Partition n}
  {m : ℕ} {B : Recovery.Book F}

open NR15.Tier.Track
variable {α₀ : Upper (Fin n)} {S T : FamilyOut F (Fin n)} {f₀ : Fin n → ℤ}


theorem marked_clerk (c : Upper.Build r α₀ ρ π f σ P A₀)
    (v : NR15.Tier.Track.Sub S P) (eq : ∀ i ∈ α₀.zone, payline u 0 i = π i)
    (localEq : Matches u t α₀.zone f σ)
    (stars₀ : Realizes f σ P (stars F a α₀.zone))
    (past : ∀ j, d = some j → j.val < t ∧ (field n u j : Set (Fin n)) = α₀.zone)
    (sup : UsesBook q.h t a α₀.zone (physical α₀.zone A₀ S) d) :
    Clerk q.h t a α₀.zone (physical α₀.zone A₀ S) d := by
  refine ⟨past,⟨v.unit,(zero_physical c).2⟩,?_,?_,?_,sup⟩
  · intro w d x y e
    exact physical_unit c stars₀ ⟨v.sub e.1,e.2⟩
  · intro J w b x y e
    obtain ⟨m,z⟩ := physical_terms c (U₀:=J) ⟨v.sub e.1,e.2⟩
    exact ⟨m,z.trans (Finset.sum_congr rfl fun i l => (eq _ (m l)).symm)⟩
  · intro p s y
    rw [restricted c v]
    refine ⟨v.unit,?_,(v.realize stars₀).span⟩
    intro w b x y₀ e
    obtain ⟨d,g⟩ := stars₀.bound (v.sub e)
    exact ⟨reset_outside d (c.good.located (v.sub e))
      (fun i l => (localEq i l).1.symm.trans (y i l).1)
      (fun i l => (localEq i l).2.symm.trans (y i l).2),g⟩

theorem shrink_supplies {j : Pointer} {Z : Region} (c : Narrows Q R)
    (v : Double.Supplies Q a L f σ j (some Z) m B) :
    Double.Supplies R a L f σ j (some Z) m B := by
  intro y t b e
  exact Serves.mono (v y t b e) (fun _ a => c a)

theorem shrink_clerk {h : Plan n u} (c : Narrows Q R)
    (v : UsesBook h t a L Q (some w)) :
    UsesBook h t a L R (some w) :=
  fun f s q B e => shrink_supplies (Z:=h.forest (some w)) c (v f s q B e)

theorem Capsule.shrink (h : Capsule q β Y w Q a L)
    (c : Narrows Q R) : Capsule q β Y w R a L := by
  refine ⟨fun _ e => shrink_supplies c (h.ready _ e),?_,?_⟩
  · obtain ⟨P,f,k,g,u⟩ := h.bottom
    exact ⟨P,f,k,narrowed c g,u⟩
  intro ne
  have r := h.path ne
  refine ⟨r.top,?_⟩
  intro i m p
  obtain ⟨P,f,D,J,q,r,t,v,u⟩ := r.path i m p
  exact ⟨P,f,D,J,q,r,t,narrowed c v,u⟩

theorem Strong.shrink (h : Strong q β Y t a L Q (some w))
    (c : Narrows Q R) (v : Clerk q.h t a L R (some w)) :
    Strong q β Y t a L R (some w) := by
  obtain ⟨x,y,z⟩ := h.memo
  exact ⟨v,x,y,z.shrink c⟩

end Fast
end NR53.Recovery.Mid.Fir
