import NR15.Tier.SrPacking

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
variable {r : Route F n Y} {o l : ℕ} {init : Fin n → ℤ}
open NR53.Phys.Reader.Collect.ByOwner

variable {owner : Mem ℕ} {tag : Fin n → Y} {w : Mem F}
  {η : Fin n → F}
variable {b₀ : Canvas F} {d₀ : Header}

variable {probe' : ℕ → Fin n → F}

def Moves (r : Route F n Y) (o l : ℕ) (pivot : Fin n) (k : ℕ)
    (probe probe' : ℕ → Fin n → F) :=
  ∀ i < k, probe i = changeAt pivot (summed (r.columns o l)) *ᵥ probe' i

theorem transfer (h : Segment r color o l pivot)
    (w : Point τ r a color init o κ π p G)
    (b : Laid τ r o l pivot a color κ π p G z)
    (e : Scale n a m (zeroInput τ a κ π))
    (j : Clearance τ r o l pivot color z L)
    (u : Saw s (conclude z) k (marked r o l pivot) (r.contact o) L (ray r o l pivot) probe)
    (g : Moves r o l pivot k probe probe') :
    let y := thin (conclude z)
    let κ' := record y
    let π' := leafPrice n y
    let p' := evalAt n y.1.1.1.2
    Picture τ r a color init (o+l) κ' π' p' (exiting L pivot (r.columns o l)) k probe' (resume s) ∧
      Scale n a (m+1) (zeroInput τ a κ' π') := by
  obtain ⟨x,q⟩ := done h b e
  have d := shift h w b j
  unfold Laid at b
  obtain ⟨z₀,y₀⟩ := packing x q b.ground b.depth u.current.thin_eq u.copied
  refine ⟨⟨d,z₀,?_,u.current.count,?_⟩,y₀⟩
  · intro i j m
    rw [delivered h]
    exact u.raw.value i j (m.trans_eq x.height.symm)
  intro i m
  rw [exiting,← Matrix.mulVec_mulVec,← g i m]
  exact u.current.bank i m

theorem traverse (h : Segment r color o l pivot)
    (e : Picture τ r a color init o κ π p G k probe b₀)
    (x : Scale n a m (zeroInput τ a κ π))
    (w : Blueprint r o l pivot k probe d₀)
    (g : Moves r o l pivot k probe probe') :
    ∃ z L v ticks,
      Laid τ r o l pivot a color κ π p G z ∧
      Clearance τ r o l pivot color z L ∧
      Saw v (conclude z) k (marked r o l pivot) (r.contact o) L (ray r o l pivot) probe ∧
      Trace (b₀.start d₀) v ticks ∧
      let y := thin (conclude z)
      let κ' := record y
      let π' := leafPrice n y
      let p' := evalAt n y.1.1.1.2
      Picture τ r a color init (o+l) κ' π' p' (exiting L pivot (r.columns o l)) k probe' (resume v) ∧
        Scale n a (m+1) (zeroInput τ a κ' π') := by
  obtain ⟨z,b⟩ := arrange h e.math
  obtain ⟨L,v,t,j,u,f⟩ := by_road h b (see h b e w)
  exact ⟨z,L,v,t,b,j,u,f,transfer h e.math b x j u g⟩

end Dual
end NR15.Small.Screen

