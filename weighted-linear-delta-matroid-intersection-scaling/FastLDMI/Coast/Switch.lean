import FastLDMI.Coast.Launch
import FastLDMI.Arms.TJ.Repivot

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Coast
open Arms Polar Port Gale
open Arms.Portal
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

open Arms.TJ
variable {f : Site V K → V} {l r : List V}


theorem rotate (e : Bright h B X) (b : Turn X i) : Bright h B (pivotAt X i) := by
  refine ⟨e.whole,b.mem,inv_mul_cancel₀ b.nz,?_⟩
  intro g m
  obtain ⟨t,n,l,k⟩ := e.power g (mt (b.off e.mem e.one).mpr m)
  exact ⟨t,n,l,b.test.mpr k⟩

theorem turn (w : Journey h B s P t) (f : Site V K → V)
    (u : ∀ X ∈ P, Turn X (f X)) : Journey h B s (P.map (turns f)) t := by
  induction w with
  | nil => exact .nil _
  | cons v e c _ ih =>
    have b := u _ (.head _)
    exact .cons (X := turns f _) (rotate v b) e (b.cross c) (ih (fun _ m => u _ (.tail _ m)))

theorem Lane.rotate (w : Lane h q B s P t) (f : Site V K → V)
    (u : ∀ X ∈ P, Turn X (f X)) : Lane h q B s (P.map (turns f)) t :=
  ⟨turn w.journey f u,w.mirror⟩

theorem to_last (w : Journey h B s P t) (e : X ∈ P) :
    Cross B X.zone t X.normal (B X.pivot) := by
  obtain ⟨_,_,rfl⟩ := List.append_of_mem e
  obtain ⟨_,_,v⟩ := w.split
  obtain ⟨_,_,_,c,d⟩ := v.step
  exact c.restrict Subset.rfl d.sub

theorem replace (w : Journey h B s P t) (e : X ∈ P) (b : Turn X i)
    (c : Calm h B u) (n : u ⊆ t) (y : sees h B u g (B X.pivot)) :
    sees h B u g (B i) := by
  apply y.scale c (X.normal i)⁻¹
  intro j m
  rw [(to_last w e).entries _ b.mem _ (n m),inv_mul_cancel_left₀ b.nz]

theorem change_row (y : Row B s X) (b : Turn X i) : Row B s (pivotAt X i) := by
  obtain ⟨j,k,n,r,u⟩ := y
  refine ⟨j,k,n,?_,?_⟩
  · exact (u i b.mem).symm ▸ mul_ne_zero b.nz r
  intro l p
  simp only [pivotAt,Pi.smul_apply,smul_eq_mul,u _ b.mem,u _ p]
  rw [mul_comm (X.normal i)⁻¹,mul_assoc,inv_mul_cancel_left₀ b.nz]


end
end FastLDMI.Coast
