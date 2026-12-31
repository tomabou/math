import NR53.DunlinLedgerChain
import NR53.WideLabLedgerCrop
import NR53.WideLabUpperFactor
import NR53.DunlinChainMoves
import NR53.DunlinChainAway
import NR53.WideLabUpperBake
import NR53.DunlinRouteInclude
import NR53.DunlinRouteInside
import NR53.DunlinPatchFull
import NR53.DunlinRouteDivide
import NR53.WideLabUpperReversal
import NR53.DunlinRealRow
import NR53.DunlinBasisRotate
import NR53.DunlinAtlasDictionary
import NR53.WideLabLedgerLineage

/-! Each internal correction is confined to its own original axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
section
open Matrix Finset Module Skew
open scoped Classical

section
variable {F V : Type} [Field F] [DecidableEq F]
  {n m t : ℕ} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m}
  {g h : V} {l l' : List V} {B : Base V n} {D D' : V → Act F n}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L S : Set (Fin n)} {a b i j : Fin n} {p s : Fin n → ℤ}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {A Z : Form F (Fin n → F)} {G R : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {H : Form F (Fin m → F)} {Y : List (Fin m)}
  {x : Ext F (Fin n → F)} {X : List (Fin n)}

theorem patch_confined (H : Form F (Fin m → F)) (e : Fin m ↪ Fin n) (L : Set (Fin n)) :
    Confined (pairing (localForm e L H)) L := by
  let K := localForm e L H
  have off : ∀ i ∉ L, K.val (axis F i) = 0 := local_off e H
  refine confine (fun _ _ _ h => h.contract K) ?_ K.one ?_
  · intro i h x
    rw [pairing_apply,pairing_apply,basisElt,K.expand,off _ h,map_zero,
      LinearMap.zero_apply,add_zero]
  intro x y m g
  have f : K.C y = y := by
    induction g with
    | unit => exact K.one
    | zero => exact map_zero _
    | add _ _ b c => rw [map_add,b,c]
    | scale r _ b => rw [map_smul,b]
    | left e _ b => rw [basisElt,K.expand,off _ e,map_zero,LinearMap.zero_apply,add_zero,b]
  have t : ∀ i ∈ L, ∀ j ∈ Lᶜ, K.val (axis F i) (axis F j) = 0 := by
    intro _ _ j h
    rw [K.skew,off _ h,LinearMap.zero_apply,neg_zero]
  change K.C (x*y) = K.C x*y
  rw [m.factor g t,f]

end

/-! D.2. One simultaneous correction of the entire chain, with each pin reversal and each internal contact counted exactly once. -/
section
variable {F V : Type} [Fintype V] [Field F] [DecidableEq F]
  {n m t : ℕ} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m}
  {g h : V} {l l' : List V} {B : Base V n} {D D' : V → Act F n}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L S : Set (Fin n)} {a b i j : Fin n} {p s : Fin n → ℤ}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {A Z : Form F (Fin n → F)} {G R : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {H : Form F (Fin m → F)} {Y : List (Fin m)}
  {x : Ext F (Fin n → F)} {X : List (Fin n)}

theorem Change.simultaneous (c : Change e B D D' H Y)
    (u : ∀ g, Confined (U g) (B.area g))
    (d : ∀ g, B.legal g (D g)) (d' : ∀ g, B.legal g (D' g))
    (n₀ : l.Nodup) (x : Ext F (Fin n → F)) :
    chain B U D' l x =
      pairing (patches e B H l) (toggle F (turns D D' l) (chain B U D l x)) := by
  induction l generalizing x with
  | nil => exact (empty_action x).symm
  | cons g l ih =>
    obtain ⟨notin,ok⟩ := List.nodup_cons.mp n₀
    have apart (k : V) (m : k ∈ l) : Disjoint (B.area g) (B.area k) :=
      B.apart g k (by rintro rfl;exact notin m)
    have off (k : V) (m : k ∈ l) : ∀ i ∈ Upper.turn (D g).pin (D' g).pin, i ∉ B.area k :=
      fun _ h => Set.disjoint_left.mp (apart k m) (in_turn d d' h)
    have away : ∀ i ∈ turns D D' l, i ∉ B.area g := by
      intro i h
      obtain ⟨k,m,t⟩ := occurs h
      exact Set.disjoint_left.mp (apart k m).symm (in_turn d d' t)
    have f := patch_confined H e (B.area g)
    simp only [chain,LinearEquiv.trans_apply,c.identity g,patches,turns,Upper.add_pairing,
      Spin.append]
    rw [ih ok,chain_pass u d f apart,chain_toggle u d off,away_toggle f.remote f.inside away]

end

/-! The full chain on the original axes now acts as the old chain followed by the visible pin flips and the correction in current coordinates. -/
section
variable {F V : Type} [Field F] [DecidableEq F]
  {n m t : ℕ} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m}
  {g h : V} {l l' : List V} {B : Base V n} {D D' : V → Act F n}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L S : Set (Fin n)} {a b i j : Fin n} {p s : Fin n → ℤ}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {A Z : Form F (Fin n → F)} {G R : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {H : Form F (Fin m → F)} {Y : List (Fin m)}
  {x : Ext F (Fin n → F)} {X : List (Fin n)}
open Crop
variable [Fintype V] {c : Upper (Fin m)}
  {ρ : Fin m → Fin m} {π χ p₀ s₀ : Fin m → ℤ}
  {k j₀ : Fin m}
variable {E E' B₀ B₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {z : Ext F (Fin m → F)} {W Y₀ Y₁ : List (Fin m)}
  {M N : Form F (Fin m → F)} {φ : Fin m → Fin m} {w b₁ : ℤ}
  {Q : FamilyOut F (Fin m)}

theorem Change.update_tracks (y : Change e B D D' H Y) (d : Synced e B D c ρ π χ)
    (d' : ∀ g, B.legal g (D' g)) (u : ∀ g, Confined (U g) (B.area g))
    (n₀ : l.Nodup) (all : ∀ g, g ∈ l)
    (v : Tracks e (chain B U D l) E)
    (r : Upper.Residue c p₀ s₀ H) (s : c.Separate) :
    ∃ L : List (Fin m), L.Nodup ∧ (∀ i, i ∈ L ↔ i ∈ Y ∧ i ∈ c.hidden) ∧
      Tracks e (chain B U D' l) ((E.trans (toggle F L)).trans (pairing H)) := by
  obtain ⟨L,q,m,a⟩ := y.preimage d d' n₀ all
  refine ⟨L,m,a,?_⟩
  intro z
  rw [y.simultaneous u d.valid d' n₀,← q,v,teleport_all e]
  have h := track_pair e (patches e B H l)
  rw [d.patched r s n₀ all] at h
  rw [h]
  rfl

/-! D.3. Cancel a virtual change of pin in the exterior algebra before comparing the old and new scalar rows. No equality of the signs of different candidates is needed. -/
theorem compare_vacuum
    (r : Upper.Reversal c ρ φ π p₀ χ B₀ M w b₁ z Y W s₀ Q B₁ N H)
    (nz : vac (M.C (term F W.reverse * z)) ≠ 0)
    (perm : (Y++W).Perm (Y₁++Y₀))
    (off : ∀ y, E ((toggle F Y₀).symm y) = (toggle F Y₀).symm (E y))
    (y : Ext F (Fin m → F)) :
    vac (M.C (B₀ (E ((toggle F Y₀).symm y)))) ≠ 0 ↔
      vac (N.C (B₁ (H.C (toggle F Y₁ (E y))))) ≠ 0 := by
  obtain ⟨a,h,f⟩ := split_inverse (F:=F) perm
  have t := r.value (toggle F Y₁ (E y))
  rw [f,map_smul,map_smul,map_smul,smul_eq_mul] at t
  rw [off]
  simpa only [ne_eq,mul_eq_zero,not_or,not_false_eq_true,h,nz,true_and,and_true] using
    (show a * vac (M.C (B₀ ((toggle F Y₀).symm (E y)))) ≠ 0 ↔
      vac (N.C (B₁ (H.C (toggle F Y₁ (E y))))) * vac (M.C (term F W.reverse * z)) ≠ 0 from
      by rw [t])

/-! A full step of D.3, valid for all exterior inputs before dropping the consumed singleton axes. -/
theorem Change.advance
    (a : Synced e B D c ρ π χ) (u : ∀ g, Confined (U g) (B.area g))
    (b : Tracks e (chain B U D l) E)
    (n₀ : l.Nodup) (all : ∀ g, g ∈ l)
    (r : Upper.Reversal c ρ φ π p₀ χ B₀ M w b₁ z Y W s₀ Q B₁ N H)
    (nz : vac (M.C (term F W.reverse * z)) ≠ 0)
    (outside : ∀ i ∈ W, i ∉ c.zone)
    (act : Change e B D D' H Y) (d' : ∀ g, B.legal g (D' g))
    (s : Y₀.Nodup) (v : ∀ i, i ∈ Y₀ ↔ i ∈ Y++W ∧ i ∉ c.hidden) :
    ∃ E', Tracks e (chain B U D' l) E' ∧
      ∀ y, vac (M.C (B₀ (E ((toggle F Y₀).symm y)))) ≠ 0 ↔
        vac (N.C (B₁ (E' y))) ≠ 0 := by
  obtain ⟨L,m,h,t⟩ := act.update_tracks a d' u n₀ all b r.residue r.display.clean.build.separate
  refine ⟨_,t,?_⟩
  exact compare_vacuum r nz (split_perm r.nodup outside s v m h)
    (chain_out a u b (fun i j => ((v i).mp j).2))

/-! D.3 invariant for a full physical step including pivot, internal correction, deletion of singleton axes and address reindexing. -/
section
open NR53.Branched
open scoped symmDiff
variable {r p₁ : ℕ} {S T : Selection r} {J V₀ : Selection p₁}
  {τ : Reprice.Task (Ordinary.Name p₁ S) m}
  {τ' : Reprice.Task (Ordinary.Name p₁ T) t}
  {a₀ : Layout p₁ S m} {K : Mat F r p₁}
  {G₀ G₁ : Ext F (Fin t → F) ≃ₗ[F] Ext F (Fin t → F)}

theorem Change.real_step
    (a : Synced e B D c ρ π χ) (u : ∀ g, Confined (U g) (B.area g))
    (b : Tracks e (chain B U D l) E)
    (n₀ : l.Nodup) (all : ∀ g, g ∈ l)
    (r₀ : Upper.Reversal c ρ φ π p₀ χ B₀ M w b₁ z Y W s₀ Q B₁ N H)
    (nz : vac (M.C (term F W.reverse * z)) ≠ 0)
    (outside : ∀ i ∈ W, i ∉ c.zone)
    (act : Change e B D D' H Y) (d' : ∀ g, B.legal g (D' g))
    (h : Branched.Represents K J S a₀ (row M B₀ E))
    (sub : T ⊆ S) (v : ∀ i, i ∈ a₀.used V₀ T ↔ i ∈ Y++W ∧ i ∉ c.hidden)
    (q : Restart.Maps τ' (a₀.restrict sub) f) (new : Tracks (f.trans e) (chain B U D' l) G₀)
    (t₀ : Tracks f B₁ G₁) :
    Branched.Represents K (J ∆ V₀) T (Branched.layout τ') (row (N.pull (incl F f)) G₁ G₀) := by
  obtain ⟨E₁,s,y⟩ := act.advance a u b n₀ all r₀ nz outside d' (a₀.fresh V₀ T) v
  have shifted : Branched.Represents K (J ∆ V₀) T (a₀.restrict sub) (row N B₁ E₁) :=
    h.rotate sub (a₀.fresh V₀ T) rfl y
  exact row_shrink shifted q (nested_tracks s new) t₀

end

end

end

/-! The visible projection of the upper pivot gives the next real coordinate origin. The sole lower change used is the one performed by the stored ledger. -/
section
open Matrix Finset Module Skew Crop NR53.Branched Wedge.Recover
open scoped Classical symmDiff
variable {F V : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V]
  {n m t r p h : ℕ} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m}
  {S T : Selection r} {J K J₀ J₁ : Selection p}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {τ' : Reprice.Task (Ordinary.Name p T) t}
  {D D' : V → Act F n} {c : Upper (Fin m)} {c' : Upper (Fin t)}
  {root ρ φ : Fin m → Fin m} {π χ q q' : Fin m → ℤ}
  {Q Q' : FamilyOut F (Fin m)} {β : Spin.Structure (Fin m)}
  {B₀ B₁ E : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {M N H : Form F (Fin m → F)}
  {Z W : List (Fin m)} {y : Ext F (Fin m → F)} {a b : ℤ}
  {G : Ext F (Fin t → F) ≃ₗ[F] Ext F (Fin t → F)}
variable {o : Atlas F V n r p}
variable {ρ₁ φ₁ : Fin t → Fin t} {π₁ χ₁ : Fin t → ℤ} {Q₁ : FamilyOut F (Fin t)}

set_option maxHeartbeats 1100000 in
theorem Atlas.Sound.rebase
    (u : o.Sound A w L J τ e D c root ρ π q χ Q B₀ M)
    (r₀ : Upper.Reversal c ρ φ π q χ B₀ M a b y Z W q' Q' B₁ N H)
    (nz : vac (M.C (term F W.reverse * y)) ≠ 0)
    (out : ∀ i ∈ W, i ∉ c.zone)
    (act : Change e o.base D D' H Z) (sub : T ⊆ S)
    (addr : Restart.Maps τ' ((Branched.layout τ).restrict sub) f)
    (fr : UpperFrame f c c') (tr : Tracks f B₁ G)
    (nm : UpperFile.Wave.Named τ' c' φ₁) (lb : Refill.Labels φ₁ ρ₁ c')
    (display : Upper.Display true c' ρ₁ π₁ (q' ∘ f) χ₁ Q₁ G (N.pull (incl F f)))
    (s : Synced (f.trans e) o.base D' c' ρ₁ π₁ χ₁)
    (fees : π₁ = twist (Z++W) π ∘ f)
    (o₁ : ∀ i, χ₁ i % 2 = 1) (un : c'.uniform χ₁)
    (ext : ∀ i ∉ c.zone, q' i = twist W q i)
    (v : ∀ i, i ∈ (Branched.layout τ).used K T ↔ i ∈ Z++W ∧ i ∉ c.hidden) :
    o.Sound A w L (J ∆ K) τ' (f.trans e) D' c' φ₁ ρ₁ π₁ (q' ∘ f) χ₁ Q₁ G
      (N.pull (incl F f)) := by
  obtain ⟨_,d⟩ := u.build
  have path := u.path.updated u.synced (fun _ _ h => h.positive d) out
    r₀.residue.legal act (fun g => (s.valid g).held.current)
  refine ⟨?_,path,s,nm,lb,⟨true,display.clean.build⟩,o₁,un,display.legal,?_,?_,?_⟩
  · intro i
    exact (congrArg e (addr.pair i)).trans (u.leg i)
  · intro i h
    have m : f i ∉ c.zone := fun z => h (fr.full.mem.mpr z)
    have n : f i ∉ Z := fun z => m (r₀.subset _ z)
    rw [fees,Function.comp_apply,Function.comp_apply,ext _ m]
    simp only [twist,List.mem_append,n,false_or,u.outside _ m]
  · rw [fees]
    exact real_prices fr u.rates sub v addr
  · intro E' t
    obtain ⟨E,_,_,r,_⟩ := u.dictionary
    exact act.real_step u.synced o.data.confined r o.nodup o.all r₀ nz out s.valid
      (u.real E r) sub v addr t tr

end

end NR53.Wedge.Spin.Deferred.Ledger
