import NR15.Tier.SrSeen

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen
open NR53 Finset Matrix NR53.Skew NR53.Skew.Hubs NR53.Wedge
open NR53.Phys NR53.Front NR53.Front.Look NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {n a m : ℕ}
  {I : Type*} {T : I → ℝ} {z y : Cabinet F} {f g : Grid F}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {A C : Matrix (Fin n) (Fin n) F}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
  {w : Look R z P}
open NR53.Repair NR53.Repair.Actual
variable {c d : Command F} {u : Mem F} {x : Fin n → F} {k : ℕ}
variable {K L G : Matrix (Fin n) (Fin n) F} {price delay : Fin n → ℤ}
  {α t : ℤ} {color : Fin n → Bool} {W : (Fin n → F) →ₗ[F] (Fin n → F)}
   {probe : ℕ → Fin n → F}
open NR53.Wedge.Spin NR53.Phys.Reader NR53.Branched NR53.Branched.Refill
variable {V X Y : Type} [Fintype V] [Fintype X] {pivot : Fin n}
  {times : V → ℤ} {arm : V → Fin n → F} {τ : Reprice.Task X n}
  {q r₀ : Fin n → Y} {π p : Fin n → ℤ} {κ : Replace.Packet F}
  {β : Spin.Structure (Fin n)} {labels : Mem ℕ} {fees : Mem ℤ}
variable {Q : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)} {g₀ : Fin n → Fin n} {G₀ : Fin n → FamilyOut F (Fin n)}
  {file : Refill.File F} {budget : ℕ}
variable {b : Started τ r₀ a pivot price delay K G arm W color κ π p labels fees u budget z}
  {N : (Fin n → F) →ₗ[F] (Fin n → F)}
open Archive
open NR53.Phys.Reader.Collect
namespace Dual
variable {v v' : View F} {J : Matrix (Fin n) (Fin n) F}
variable {s : View F}

theorem arrive (a : Launch pivot price delay K arm G R z P)
    (h : Joined pivot price delay times color arm K) (j : Walk R z P y)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B (transport G (adjusted pivot delay K arm)) M)
    (u : Pulls G M W) (v : Preserves G color (shade n z))
    (b : Saw s z k (adjusted pivot delay K arm) J G (center pivot arm) probe) :
    ∃ G' N s' l, Exit pivot price delay K arm color z y A root W N G' ∧
      Saw s' y k (adjusted pivot delay K arm) J G' (center pivot arm) probe ∧ Trace s s' l := by
  obtain ⟨G',N,s',l,e,b',c,y',l',b₁,b₂⟩ := walk j a.frame h.separated h.initial q u v b
  rw [zero_add] at e b'
  obtain ⟨k',r⟩ := e.control h.separated h.initial
  obtain ⟨m,n,p,_⟩ := h.outlet k' a.limit b' r
  exact ⟨G',N,s',l,⟨l',c,r,y',n,m,pivot_side h y',a.spent h j,p⟩,b₁,b₂⟩

theorem depart
    (b : Started τ r₀ a pivot price delay K G arm W color κ π p labels fees u budget z)
    (h : Joined pivot price delay times color arm K)
    (v : Saw s z k (adjusted pivot delay K arm) J G (center pivot arm) probe) :
    ∃ G' N s' l,
      Exit pivot price delay K arm color z (conclude z) (Uncut.change (adjusted pivot delay K arm) W)
        (Recording.label τ) W N G' ∧
      Saw s' (conclude z) k (adjusted pivot delay K arm) J G' (center pivot arm) probe ∧
      Trace s s' l := by
  obtain ⟨_,_,_,_,_,_,_,_,a,q,u,v'⟩ := b.ready
  exact arrive a h (Front.walk a.ready) q u v' v



theorem restore_table (a : summed arm pivot = 0) :
    transport (exiting G pivot arm) (afterTable pivot K arm) = transport G K := by
  have t := (Matrix.isUnit_iff_isUnit_det _).mp (change_unit a)
  rw [afterTable,transport_comp,exiting,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ t,Matrix.mul_one]

end Dual
end NR15.Small.Screen

