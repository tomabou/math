import FastLDMI.Global.Finder.Purity
import FastLDMI.Global.Finder.Merge

/-! # Purity of the compressed choice system from purity of the uncompressed chart -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
    {k : V} {g : V → G} {h : Heads g} {C : Change V K}
    {S : Table V K} {W : Finset V → Prop} {D : Finset V}
    {r f : V → K} {l : ℤ} {B : Matrix V V K}
    {a : Allowed g} {R : Table.Tables g K}
    {L : G → Type} {P : Rep V K}


open Table

theorem basis_empty (v : IsUnit B.det) (p : Plane P) :
    Shows (basis B * P) ∅ ↔ Shows P ∅ := by
  have b := basis_coord (D := univ) v (.inr rfl)
  have u := basis_iso v
  rw [← apart_horizontal _ (u.map p),← apart_horizontal _ p,← u.apart P]
  exact ⟨fun h x m y => h _ m ((b.on_iff x).mpr y),
    fun h x m y => h _ m ((b.on_iff x).mp y)⟩

namespace Join
variable (u : Join g R h B k f l)
    (v : Firm k ((node g R B k f).rise k l))
include u v

theorem clean (j : (node g R B k f).legal D) (x : (node g R B k f).Exact D P)
    (z : Shows P ∅) : D = ∅ := by
  obtain ⟨y,w⟩ := (u.ordinary.tight_empty j).mp ⟨_,x,z⟩
  obtain ⟨Q,t,n⟩ := (v.tight_empty j).mpr ⟨y,w⟩
  exact v.clean _ j Q t n

theorem real_neutral
    (p : Arms.Real (offer h R a) (accepts h (slide (tight (join g R).q B))) (parts g D)) :
    D = ∅ := by
  obtain ⟨y,x,m⟩ := p
  have s := exact_join (R := fun i => (y i).plane) (fun i => (u.child i).toSafe)
    (J := D) (fun i => (m i).2.2)
  have e := s.act u.price_map
  rw [fuse_lead u.ready u.alt u.price] at e
  have b := tight_alt u.alt (join g R).q
  refine u.clean v (fun i => (m i).2.1) e ?_
  rw [fuse,Matrix.mul_assoc]
  exact (basis_empty (fan_unit u.ready.exact.unit)
    ((slide_iso b).map (product_plane y))).mpr x

theorem neutral [∀ i, Fintype (L i)]
    {F : Flags (Part g) (Ports h K) L} (m : F.Exact (tests h K) (offer h R a))
    (n : ∀ i j, (F i).support j = ∅ → (F i).level j = 0)
    {j : ∀ i, L i}
    (ok : accepts h (slide (tight (join g R).q B)) (F.virtual j)) :
    ∀ i, (F i).level (j i) = 0 := by
  obtain ⟨w,y,z⟩ := m.realize (accepts_context (slide_iso (tight_alt u.alt _)) h) ok
  have e : paste g (F.supports w) = ∅ := u.real_neutral v (a := a) (by rw [Arms.restore]; exact z)
  intro i
  have m : (F i).level (w i) = 0 := n i _ (by
    change F.supports w i = ∅
    rw [← cut_paste g (F.supports w) i,e]
    ext; simp)
  rcases y i with t|t
  · rw [t,m]
  unfold Flag.improves at t
  omega

end Join

end
end FastLDMI.Global.Finder
