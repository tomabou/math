import NR15.Root.MdStore
import NR53.WideLabLedgerOrient

/-! Synchronous storage of a second frontier. During a period the real-axis
names stay fixed. Previous virtual leaves all occur strictly inside this one. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew
open Wedge.Recover Ledger
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D : V → Act F n} {θ ρ : (Fin n) → (Fin n)} {π₀ π χ τ π₁ χ₂ p₂ s₂ : (Fin n) → ℤ}
  {l : ℤ} {j₀ i₀ : (Fin n)} {H : Form F ((Fin n) → F)}
  {Γ : V → Upper (Fin n)} {U : V → (Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F ((Fin n) → F) ≃ₗ[F] Ext F ((Fin n) → F)}

variable {z : Storage B D θ π₀ Γ U P}

def Assembled (z : Storage B D θ π₀ Γ U P)
    (c : Upper (Fin n)) (π₁ χ₂ τ χ : (Fin n) → ℤ)
    (Q : FamilyOut F (Fin n)) (A₀ : (Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))) : Prop :=
  ∃ (d : Upper (Fin n)) (S : Finset V) (l : List V),
    Fills Γ c d S ∧ l.Nodup ∧ l.toFinset = S ∧
    Surface Eq P (↑S : Set V) d θ c.hidden π₁ χ₂ τ χ
      (∑ g ∈ S, Ledger.amounts B D g) (∑ g ∈ S, Ledger.weights B D g)
      Q A₀ ((Ledger.chain B U D l).trans A₀)

theorem Assembled.ground
    (z : Storage B D θ π₀ Γ U P)
    (h : Hinged (.refl _) B D (.real β) ρ π χ π₀ π₁ χ₂)
    (b : Built r₀ β π τ χ Q A₀) :
    Assembled z (.real β) π₁ χ₂ τ χ Q A₀ := by
  refine ⟨.real β,∅,[],.real _,List.nodup_nil,rfl,?_⟩
  rw [sum_empty,sum_empty,coe_empty]
  exact (Surface.ground (.real b) h.sign).adjust h.sign h.sign
    (fun i t => by
      obtain ⟨u,y⟩ := h.ordinary i t (by simp [Upper.hidden])
      exact ⟨u.symm,y.symm,rfl,rfl⟩)
set_option maxHeartbeats 1100000 in
theorem Assembled.cut (z : Storage B D θ π₀ Γ U P)
    (h : Hinged (.refl _) B D (.cut l β) ρ π χ π₀ π₁ χ₂)
    (y : 0 < l) (u : j₀ ∈ β.zone) (a : ∀ i ∈ β.zone, ρ i = j₀)
    (b : ∀ i ∈ β.zone, π i = τ i) :
    Assembled z (.cut l β) π₁ χ₂ τ χ (leaf F τ χ j₀ β.zone) (LinearEquiv.refl F _) := by
  obtain ⟨g,v⟩ := h.covered l β ⟨rfl,rfl⟩
  have eq : β.zone = (Γ g).zone := by
    rw [z.zone]
    exact Set.ext (fun i => (v.zone i).symm)

  have j : j₀ = (D g).pin := (a j₀ u).symm.trans (v.pin j₀ u)
  let p := stretch (edge (B.axis g) (D g).pin (B.price g)) (D g).pin l
  let s := edge (B.axis g) (D g).pin B.side
  have price (i) (m : i ∈ β.zone) : p i = τ i := (v.fee i m).symm.trans (b i m)
  have color (i) (m : i ∈ β.zone) : s i = χ i := (v.hue i m).symm
  refine ⟨_,{g},[g],.cut eq,by simp,by simp,?_⟩
  rw [sum_singleton,sum_singleton,coe_singleton,Upper.hidden,← Crop.leaf_change u price color,j,eq]
  apply (z.loaded g l y).adjust z.odd (edge_odd z.odd _ _)
  intro i v
  have m : i ∈ β.zone := eq.symm ▸ (show i ∈ (Γ g).zone from v)
  exact ⟨(h.enclave i m).1.symm,(h.enclave i m).2.symm,price i m,color i m⟩

/-! Add the hidden price and sign shifts on a disjoint merge and concatenate the Ledger.chain. -/
set_option maxHeartbeats 780000 in
theorem Assembled.join (u : Assembled z c π₁ χ₂ τ χ Q A₀)
    (v : Assembled z a₁ π₁ χ₂ τ χ Q' A₁)
    (sep : Disjoint c.zone a₁.zone) (f : Confined A₀ c.zone)
    (o : ∀ i, χ₂ i % 2 = 1) (y : ∀ i, χ i % 2 = 1) :
    Assembled z (.merge c a₁) π₁ χ₂ τ χ (combine Q Q') (A₀.trans A₁) := by
  obtain ⟨a,S,l,g,n,t,r⟩ := u
  obtain ⟨b,T,k,h,m,w,s⟩ := v
  have d := g.disjoint h z sep
  refine ⟨_,_,l++k,.merge g h d,?_,by rw [List.toFinset_append,t,w],?_⟩
  · apply List.nodup_append.mpr
    refine ⟨n,m,?_⟩
    intro i p j q e
    subst j
    exact Finset.disjoint_left.mp d (t ▸ List.mem_toFinset.mpr p) (w ▸ List.mem_toFinset.mpr q)
  rw [sum_union d,sum_union d,coe_union,z.factor h w sep f]
  have u : Disjoint a.zone b.zone := by rw [← g.zone,← h.zone];exact sep
  exact r.join s (Set.disjoint_left.mpr fun _ a b => Finset.disjoint_left.mp d a b) u o y

/-! The composed lower Ledger.chain is unchanged at each genuine upper parent. -/
theorem Assembled.rise {v : Fin n → F} {t : v j₀ = 1}
    (u : Assembled z c π₁ χ₂ τ χ Q A₀) (o : ∀ i, χ₂ i % 2 = 1) (y : ∀ i, χ i % 2 = 1)
    (b : 0 < l) (pin : j₀ ∈ c.zone) (g : Legal τ χ H) (w : Allowed τ χ j₀ v)
    (off : Confined (liftAt H j₀ v t) c.zone)
    (f : Realizes (stretch τ j₀ l) χ (installed Q τ H j₀ v) (stars F j₀ c.zone)) :
    Assembled z (.rise l c) π₁ χ₂ (stretch τ j₀ l) χ
      (installed Q τ H j₀ v) (A₀.trans (liftAt H j₀ v t)) := by
  obtain ⟨a,S,k,h,n,m,r⟩ := u
  rw [h.zone] at pin off f
  exact ⟨_,_,k,.rise h,n,m,r.high o y b pin g w off f⟩

theorem Assembled.adjust (u : Assembled z c π₁ χ₂ τ χ Q A₀)
    (o : ∀ i, χ₂ i % 2 = 1) (y : ∀ i, χ i % 2 = 1)
    (w : ∀ i ∈ c.zone, τ i = p₂ i ∧ χ i = s₂ i) :
    Assembled z c π₁ χ₂ p₂ s₂ Q A₀ := by
  obtain ⟨a,S,k,h,n,m,r⟩ := u
  rw [h.zone] at w
  exact ⟨a,S,k,h,n,m,r.adjust o y (fun i t => ⟨rfl,rfl,w i t⟩)⟩

/-! For every enumeration the certificate for the actual labels and the graded semantics have the same operator. -/
set_option maxHeartbeats 900000 in
theorem assemble (z : Storage B D θ π₀ Γ U P)
    (b : Upper.Build r₀ c ρ π τ χ Q A₀)
    (h : Hinged (.refl _) B D c ρ π χ π₀ π₁ χ₂) :
    Assembled z c π₁ χ₂ τ χ Q A₀ := by
  induction b with
  | real b => exact .ground z h b
  | cut a b q f _ => exact .cut z h a b q f
  | merge b _ sep x y =>
    exact (x (h.first sep)).join (y (h.second sep)) sep b.confined h.odd h.sign
  | @raise c ρ π p s Q A₀ l j v pin H _ a m g r off small _ f ih =>
    exact (ih h.child).rise h.odd h.sign a m r g (isolated (h:=pin) m off small) (f l a)
  | adjust _ o eq ih =>
    exact (ih (h.before o (fun i m =>
      ⟨(eq i m).1,(eq i m).2.2⟩))).adjust h.odd o
      (fun i m => ⟨(eq i m).2.1,(eq i m).2.2.1⟩)

theorem Storage.surface (z : Storage B D θ π₀ Γ U P)
    (h : Synced (.refl _) B D c ρ π χ)
    (b : Upper.Build r₀ c ρ π τ χ Q A₀)
    (o : ∀ i, χ i % 2 = 1) (a : l₀.Nodup) (t : l₀.toFinset = univ) :
    ∃ β, Fills Γ c β univ ∧
      Surface Eq P Set.univ β θ c.hidden
        (blend (.refl _) c π₀ π) (blend (.refl _) c B.side χ) τ χ (∑ g, Ledger.amounts B D g)
        (∑ g, Ledger.weights B D g) Q A₀ ((Ledger.chain B U D l₀).trans A₀) := by
  obtain ⟨β,S,l,f,n,y,r⟩ := assemble z b (h.hinged b z.odd o π₀)
  have all := f.all z h
  subst S
  have eq := z.reorder n a (fun g => by rw [← List.mem_toFinset,← List.mem_toFinset (l:=l₀),t]; exact congrArg (g ∈ ·) all |>.to_iff)
  rw [all] at f r
  rw [eq,coe_univ] at r
  exact ⟨β,f,r⟩

/-! Every ordinary pair has one side, including those inside each uncontracted lower structure. -/
theorem Fills.oriented (u : Fills Γ c d S₀) (ok : c.Separate) (s : c.uniform χ)
    (w : ∀ g, (Γ g).uniform (B.side)) (h : Hinged (.refl _) B D c ρ π χ π₀ π₁ χ₂) :
    d.uniform χ₂ := by
  induction u with
  | real a =>
    exact Structure.uniform.congr (α:=a) s
      (fun i t => (h.ordinary i t (by simp [Upper.hidden])).2.symm)
  | @cut l β g f =>
    apply Upper.uniform.congr (w g)
    intro i m
    exact (h.enclave i (show i ∈ β.zone by rwa [f])).2.symm
  | merge _ _ _ a b => exact ⟨a ok.1 s.1 (h.first ok.2.2),b ok.2.1 s.2 (h.second ok.2.2)⟩
  | rise _ a => exact a ok s h.child


end NR53.Wedge.Spin.Deferred.Nested
