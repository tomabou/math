import NR53.TieLabStrip

/-! The postorder archive starts with the top owners read from the input surface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {v : Addr} {l u : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}
variable {x : Tableau F} {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {B : Matrix (Fin n) (Fin n) F}
open Reader
local notation "rc" => (Sum.inl : Fin p → Name p S)
variable {m₀ : Bool} {t : Replace.Packet F} {y : Revision F}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}

def Represents (z : Depot F) (v : Addr) (a : Layout p S n) (α : Spin.Structure (Fin n)) :=
  ∀ i j : Fin p, label z v i.val = label z v j.val ↔
    α.together (a.leg (i,false)) (a.leg (j,false))

set_option maxHeartbeats 1100000 in
theorem issue (z₀ : Source A w J S τ C s z) (c : Chart A w J S L z R P f m g)
    (named : Names (layout τ) v) :
    ∃ α, Collect.Issued (Recording.label τ) (leafPrice n (start z 0))
      (nowPrice n z) s (Set.range (layout τ).leg) C D.B α (unroll z) ∧ Represents z v (layout τ) α := by
  have t := z₀.raw c
  obtain ⟨u,v⟩ := t.visible
  have e (i) : i ∈ Set.range (layout τ).leg ↔ Wedge.home R i ∈ Set.range (layout τ).leg := by
    rw [z₀.real_part c,z₀.real_part c,Wedge.home,R.own]
  have q := c.stack.root.data
  have b : Roll.Shows (unroll z) s (nowPrice n z) (piles n (start z 0)) (Wedge.home R) := by
    refine ⟨q.length,?_,q.hub,fun _ => rfl,fun _ => Pile.Same.refl _⟩
    intro i
    rw [← z₀.filed.trace.paint]
    simp [Front.paint,side,Front.small,unroll,Roll.layer]
    rfl
  rw [leafPrice,(printed q).1,← z₀.filed.trace.paint]
  rw [← z₀.filed.trace.paint] at b
  obtain ⟨α,b₀,sub,co⟩ := Collect.ByOwner.full (T:=fun i => P (R.ofAxis i)) (Reader.binary τ) v D.form
    (fun i j w => t.clean i j ((home_iff _ _ _).mp w)) t.depth e (z₀.flat_other c)
    t.odd b (by
      intro k l
      rw [Reader.segment _ l.2]
      have r := t.saved (R.ofAxis k)
      rw [show R.hub (R.ofAxis k) = k from l.2] at r
      exact r)
  refine ⟨α,b₀,?_⟩
  intro i j
  rw [label_eq c named,label_eq c named]
  exact ⟨fun e => co _ ⟨_,rfl⟩ _ ⟨_,rfl⟩ (Fin.ext e),fun e => congrArg Fin.val (sub _ _ e)⟩

/-! The same extraction witnesses its physical matrix, prices and incidences. -/
set_option maxHeartbeats 1100000 in
theorem archive (z₀ : Source A w J S τ C s z) (c : Chart A w J S L z R P f m g)
    (named : Names (layout τ) v) (t : InSync (layout τ) C s x) (b : Quotes.Exact n (start z 0) x.2) :
    ∃ α, Archived (layout τ) α (nowPrice n z) x false (initialArchive z) ∧
      Represents z v (layout τ) α := by
  obtain ⟨α,i,j'⟩ := issue z₀ c named
  have v := i.toVisible
  obtain ⟨h,u⟩ := located_pair t.pair v
  obtain ⟨Q,A₀,k,j,e,y⟩ := i.stored
  have p : (fun i : Fin n => x.2 i.val) = leafPrice n (start z 0) := funext b
  have a : signs (fun i : Fin n => x.1.2.1 i.val) = s := t.axes
  refine ⟨α,⟨h,by rw [a];exact u,?_,i.length,Q,A₀,matrixForm k,?_⟩,j'⟩
  · intro i l
    rw [h.zone] at l
    exact (v.exposure i l).trans (b i).symm
  · rw [a,p,t.fields]
    refine ⟨j,?_,fun i j v => by rw [matrix_at,e _ _ v],y⟩
    rw [← z₀.filed.trace.paint]
    exact fun i j => (c.stack.root.priced i).lower j

/-! Keep all top incidences through the actual normalization of width-two layers. -/
section
open Spin.Fold Reduce.Peel

theorem peeled (m : Archived a α q x m₀ t) (h : Holds A w L J S a d v l x)
    (o : Represents z v a α) (tw : Twin a (shades n x)) :
    let u := Reduce.Peel.clean n x t
    Holds A w L J S a d v l u.1 ∧
      ∃ β, Archived a β q u.1 false u.2 ∧ Represents z v a β := by
  obtain ⟨P₀,A₀,H₀,c,g,f,r⟩ := m.stored
  obtain ⟨xs,b,_,u,β,Q₀,k,z,_⟩ := Spin.Fold.ByOwner.forest c (sign_odd _)
  obtain ⟨γ,B,E,e,y,p₀,r₀⟩ := Spin.Fold.ByOwner.strip k (sign_odd _)
  have a₀ := z.trans e
  have u₀ : Aligned a β := ⟨z.zone.trans m.sites.zone,fun V => z.edge (m.sites.closed V)⟩
  have j := Reduce.stack u (m.length.trans b.symm)
  have v₀ := Reduce.Peel.gather (π:=fun i => x.2 i.val) j (Layout.peers k u₀) (p₀:=x.2) (fun _ => rfl)
  obtain ⟨h₀,b₀⟩ := h.peeled tw u₀ k y p₀ r₀ r v₀
  refine ⟨h₀,γ,?_,?_⟩
  swap
  · intro i j
    rw [o]
    exact ⟨fun t => a₀.back t,fun t => a₀.cross t⟩
  refine ⟨⟨a₀.zone.trans m.sites.zone,fun V => a₀.edge (m.sites.closed V)⟩,
    a₀.flat m.uniform,?_,v₀.1.1.trans y.length,Q₀,B,H₀,?_,g,
    fun i k d => f i k (a₀.cross d),b₀⟩
  · rw [e.zone]
    intro i hi
    refine Eq.trans (m.other i (by rwa [← z.zone])) (Eq.trans ?_ (v₀.2.2 i).symm)
    rw [posted,no_change k.under hi,add_zero]
  · have l₀ := y.kept v₀.1.2
    rw [← funext v₀.2.2] at l₀
    exact l₀

end

end NR53.Branched.Rescan.Renew
