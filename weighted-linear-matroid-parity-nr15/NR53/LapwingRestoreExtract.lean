import NR53.LapwingPaintChoice
import NR53.LapwingRestoreMask
import NR53.LapwingRestoreRestitution
import NR53.DunlinAtlasDictionary

/-! The side of each basis pair after restoring the hidden part is exactly the corresponding output bit. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open NR53.Branched NR53.Branched.UpperFile NR53.Branched.UpperFile.Wave
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F] {α : Addresses}
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}
open Crop
variable {V : Type} [Fintype V] {n k : ℕ} {B : Base V n} {D : V → Act F n}
  {v : Log F} {e : Fin x.width ↪ Fin n}
  
open Phys Refill Rescan.Period Recovery.Extract
open scoped Classical symmDiff
variable [DecidableEq V] {m d h : ℕ} {S U : Selection d}
  {τ : Reprice.Task (Ordinary.Name m S) x.width}
  {sub : U ⊆ S} {z : Restart.Labels} {root' : Fin x.width → Fin x.width}
  {M : Mem (Pile F)} {D₀ : ℕ} {len : Mem ℕ}
  {o : Atlas F V n d m} {K : Mat F d m} {costs : Fin m → ℤ} {L : Prices d h}
  {J J₀ : Selection m}
  {g : Fin (z.width x.bitAt) ↪ Fin x.width}
  {τ' : Reprice.Task (Ordinary.Name m U) (z.width x.bitAt)}
  {φ : Fin (z.width x.bitAt) → Fin (z.width x.bitAt)}
  {a : Upper (Fin (z.width x.bitAt))} {Q : FamilyOut F (Fin (z.width x.bitAt))}
  {G : Ext F (Fin (z.width x.bitAt) → F) ≃ₗ[F] Ext F (Fin (z.width x.bitAt) → F)}
  {f : Fin (z.width x.bitAt) → Fin (z.width x.bitAt)}
  {T : Fin (z.width x.bitAt) → FamilyOut F (Fin (z.width x.bitAt))}
open NR53.Branched.Rescan.Period.Bound Substitute.Pool Ordinary
variable {answer : Answer} {opt : ℕ × ℕ × Bool} {rank maxH width span tick N : ℕ}
  {head : Mem ℕ} {b₀ : Addr} {lit : Mem Bool}
variable {y₁ : Reentry F}
open Phys.Reader Phys.Reader.Collect Phys.Bands.Level Packing Recovery NR53.Wedge.Spin.Deferred.Blocks
variable {x₀ : Cabinet F} {r₁ η c₁ : ℕ} {stack : IndexStack F}
  {addr : Addr} {board₀ : Flip.Board F} {C₁ : Matrix (Fin n) (Fin n) F}
  {D₁ H₁ : ℕ} {s₀ : Fin n → ℤ} {R₁ : Region} {ν : V → R₁.H} {d₀ : V → ℕ}
  {e₁ : Fin y₁.width ↪ Fin n} {X : Upper (Fin y₁.width)}
  {φ₁ : Fin y₁.width → Fin y₁.width} {q₁ : Fin y₁.width → ℤ}
  {σ₁ : Reprice.Task (Ordinary.Name m (chosen d answer.2)) y₁.width}
  {P₂ : FamilyOut F (Fin y₁.width)}
  {G₁ : Ext F (Fin y₁.width → F) ≃ₗ[F] Ext F (Fin y₁.width → F)}
  {C₂ : Form F (Fin y₁.width → F)} {δ : ℝ} {solver : Code F (Blocks.Task F) IDs}
open Circuit Elim
variable {d₂ : Desk F} {out : Returned F}
  {t₁ : Fin y₁.width → Bool} {p₁ : Fin y₁.width → ℤ}
variable {changes : Selection m} {Z₁ : List (Fin y₁.width)} {old bits : Mem Bool}

theorem released_orientation
    (snd : o.Sound K costs L J σ₁ e₁ D X φ₁ φ₁ p₁ q₁ (signs t₁) P₂ G₁ C₂)
    (ink : o.Lit J (fun i => t₁ ((Branched.layout σ₁).leg (i,false)) = true))
    (cols : o.base.side = tones n r₁)
    (word : Z₁.Perm ((Branched.layout σ₁).order changes)) (i : Fin m) :
    twist Z₁ (blend e₁ X o.base.side (signs t₁)) ((Branched.layout σ₁).leg (i,false)) = 1 ↔
      i ∈ J ∆ changes := by
  let a := (Branched.layout σ₁).leg (i,false)
  let c := blend e₁ X o.base.side (signs t₁)
  have bit : a ∈ Z₁ ↔ i ∈ changes := (Set.ext_iff.mp (Restart.restored_domain word) a).trans
    (Restart.used_iff _ _ _ i false)
  have first : i ∈ J ↔ c a = 1 := by
    rw [ink i]
    dsimp only [c,a]
    by_cases q : i ∈ o.visible
    · rw [ite_eq_left q,blend_ordinary (snd.visible_iff.mp q)]
      simp [Branched.signs]
    rw [ite_eq_right q,blend_hidden (not_not.mp (mt snd.visible_iff.mpr q)),snd.leg]
  have unit : c a = 1 ∨ c a = -1 := by
    simp only [c,blend,cols,tones,Branched.signs]
    split <;> split <;> simp
  change twist Z₁ c a = 1 ↔ _
  rw [mem_symmDiff,first,twist]
  by_cases h₁ : i ∈ changes <;> rcases unit with e|e <;> simp [h₁,e,bit]

/-! Decode the actual output. A nonzero hidden support preserves every visible choice and realizes the accumulated offset exactly. -/
set_option maxHeartbeats 2000000 in
theorem Delivered.restitute
    (u : Delivered (y₁:=y₁) o solver d₂ out e₁ D X p₁ q₁ t₁ P₂ G₁ C₂)
    (snd : o.Sound K costs L J σ₁ e₁ D X φ₁ φ₁ p₁ q₁ (signs t₁) P₂ G₁ C₂)
    (seen : chosen m answer.1 = J)
    (visible : chosen m answer.1 ∩ o.visible = J₀ ∩ o.visible)
    (ink : o.Lit J (fun i => t₁ ((Branched.layout σ₁).leg (i,false)) = true))
    (cols : o.base.side = tones n r₁)
    (value : 2 * cost costs J₀ = 2 * cost costs J + o.offset D)
    (feas : Feasible K costs L J₀ (chosen d answer.2))
    (loc : InPort y₁.source σ₁ y₁.addr φ₁ y₁.hidden y₁.ranges X)
    (light : ∀ i, (Restart.Units σ₁ i).val < y₁.source.rows)
    (marks : Restart.Marks σ₁ y₁.flags)
    (gate : Restart.UniformGate σ₁ y₁.source.rows) :
    Restitution o K costs L J₀ answer y₁ σ₁ solver d₂ out e₁ D X p₁ q₁ t₁ G₁ C₂ := by
  obtain ⟨j,δ₀,Γ,U₀,sh,β,x₁,Z₀,q,t',P',A₁,B₀,E,Y,H,fill,rp,rs,hm,mask,flip⟩ := u
  obtain ⟨_,build⟩ := snd.build
  have a := fill.aligned build.separate snd.labels snd.names
    (fun g _ => old_order (o.fibres g) (sh.shape g) snd.leg)
  have pairs := both_pairs a rp.build
  have zone := fill.zone.symm.trans snd.names.zone
  have orient := fill.oriented build.separate snd.uniform (fun g => (sh.shape g).uniform (o.colors g))
    (snd.synced.hinged build o.data.odd snd.odd o.costs)
  obtain ⟨Y₀,word⟩ := Restart.restored_word pairs rp
  have pair := same_lower pairs (orient.change rs.pairs) zone
  have h := Restart.restored_form word (snd.real _ (sh.tracked o.order)) rs
  have eq := Restart.realized_price snd.rates word rs
  have rate := Restart.restored_rates snd.rates word
  have val : cost costs (J ∆ Y₀) = cost costs J₀ := by omega
  have new := same_weight_feasible feas h.basis val
  have hit : (J ∆ Y₀) ∩ o.visible = J₀ ∩ o.visible := by
    rw [snd.keeps_visible word rs.hidden,← seen,visible]
  have msk : chosen m (corrected m answer y₁.addr out.2.1).1 = J ∆ Y₀ := by
    unfold corrected
    rw [togglePairs_result loc.keys word mask,seen]
  refine ⟨j,δ₀,Γ,U₀,sh,β,Z₀,q,H,fill,rs,hm,mask,flip,pairs,zone,?_,?_⟩
  · intro i outside
    have zo : i ∉ X.zone := by rwa [loc.realm]
    have n : i ∉ β.zone := by rwa [zone]
    have m₀ : i ∉ Z₀ := fun f => n (rs.inside i f)
    rw [rs.fixed i n,twist,ite_eq_right m₀,snd.outside _ zo,
      blend_ordinary (mt (fun v => X.hidden_subset v) zo)]
  rw [msk]
  refine ⟨new,val,hit,light,loc.keys,marks,⟨?_,fun i => chosen_iff.symm⟩,gate,
    released_orientation (σ₁:=σ₁) snd ink cols word,pair,h,rate,
    fun _ => rfl⟩
  intro i
  rw [← msk]
  exact chosen_iff.symm

end NR53.Wedge.Spin.Deferred.Ledger
