import NR53.WideLabUpperHidden

/-! All data after compacting the board and refilling the mixed forest. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.UpperFile
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F]
namespace Wave
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}

section
open Crop

structure Moved (x : Wave F) (c : Upper (Fin x.width)) (root : Fin x.width → Fin x.width)
    (π q : Fin x.width → ℤ) (s : Fin x.width → Bool)
    (A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F))
    (C : Form F (Fin x.width → F)) (W : List (Fin x.width))
    (e : Fin x.left ↪ Fin x.width) (φ : Fin x.left → Fin x.left) (a : Upper (Fin x.left))
    (Q : FamilyOut F (Fin x.left))
    (G : Ext F (Fin x.left → F) ≃ₗ[F] Ext F (Fin x.left → F))
    (f : Fin x.left → Fin x.left) (T : Fin x.left → FamilyOut F (Fin x.left)) : Prop where
  layout : Assign x.shrink.1 e s
  survivors : ∀ i, i ∈ Set.range e ↔ i ∉ W
  label : ∀ i, e (φ i) = root (e i)
  key : ∀ i : Fin x.left, x.keys i.val = (φ i).val
  fixed : ∀ i, φ (φ i) = φ i
  mask : ∀ i : Fin x.left, x.virtual i.val = true ↔ i ∈ a.hidden
  fees : leafFees x.left x.shrink.table = π ∘ e
  print : Printed x.shrink x.keys e c φ φ q A₁ C (Spin.physical (forestForm C A₁)) a Q G f T
  shown : Upper.Display true a φ (leafFees x.left x.shrink.table) (q ∘ e) (tones x.left x.shrink.rows)
    Q G (C.pull (incl F e))
  uniform : a.uniform (tones x.left x.shrink.rows)
  lasting : a.Lasting φ (tones x.left x.shrink.rows)
  encoded : Flip.Encodes x.shrink.table.1
    (Spin.physical (forestForm (C.pull (incl F e)) G)) (rowBits x.left x.shrink.rows)

/-! Transport the actual updated answer into the next compact physical width. -/
theorem Next.moved
    (g : Next x c root ρ π q s P₁ A₁ C H)
    (scope : ∀ i ∉ c.zone, root i = i) (outside : ∀ i ∈ W, i ∉ c.zone)
    (singles : ∀ i : Fin x.width, x.units i.val = true ↔ i ∈ W)
    (hidden : ∀ i : Fin x.width, x.cut i.val = true ↔ i ∈ c.hidden) :
    ∃ e φ a Q G f T, Moved x c root π q s A₁ C W e φ a Q G f T := by
  obtain ⟨e,z,p⟩ := g.address singles
  obtain ⟨φ,h,k,d⟩ := g.key scope outside z p
  have m : c.zone ⊆ Set.range e := fun i r => (p i).mpr (fun t => outside i t r)
  have y (i) (r : e i ∈ c.hidden) : e (φ i) = ρ (e i) :=
    (h i).trans (Refill.same_hidden g.labels r)
  have t := g.tape
  have v := g.leaves
  rw [← g.fees] at t v
  obtain ⟨a,Q,G,f,T,j⟩ := rebuild (x:=x.shrink) z g.clear m t g.length
    g.display.cross rfl y h k g.labels v
  have r : signs s ∘ e = tones x.left x.shrink.rows := by
    change signs (s ∘ e) = _
    rw [z.rows_first]; rfl
  have valid := Crop.legal e g.display.legal
  have same := j.frame.uniform g.uniform
  have stay := j.frame.lasting g.lasting m y
  rw [r] at valid same stay
  refine ⟨e,φ,a,Q,G,f,T,z,p,h,k,d,?_,?_,j,
    ⟨j.stays.clean,valid,j.frame.full.blank g.display.cross⟩,same,stay,?_⟩
  · intro i
    rw [virtual,tab_in _ _ i.isLt,z.addr,hidden,j.frame.hidden]
  · exact (Assign.fees (x:=x.shrink) z).trans (congrArg (fun h => h ∘ e) g.fees)
  · have l := Assign.board (x:=x.shrink) z g.clear
    rw [z.rows_first] at l
    rw [j.physical]
    exact l

end

/-! The resulting contracted state, including all physical locations and visible support. -/
theorem Ready.result (d : Ready x r c root ρ π p s P₀ A₀ A Δ W)
    (scope : ∀ i ∉ c.zone, root i = i)
    (h₀ : P₀ w b t y) (a : w+weight p W = 0)
    (h : vac (A.C (term F W.reverse * t)) ≠ 0) (ch : Chose Δ c.zone A₀ t) :
    ∃ root' ρ' Z q P₁ A₁ C H e φ β Q G f T,
      Upper.Installed (x.job.session (Equiv.refl (Fin x.width))) c ρ ρ' π p (signs s) A₀ A
        w b t Z W q P₁ A₁ C H ∧
      Next x c root' ρ' (twist (Z++W) π) q (switched s (Z++W)) P₁ A₁ C H ∧
      (∀ i, root (root' i) = root i) ∧ (∀ i ∉ c.hidden, root' i = root i) ∧
      Moved x c root' (twist (Z++W) π) q (switched s (Z++W)) A₁ C W e φ β Q G f T := by
  obtain ⟨root',ρ',Z,q,P₁,A₁,C,H,g,n,u,v⟩ := d.act h₀ a h ch
  have scope' (i) (m : i ∉ c.zone) : root' i = i :=
    (v _ (fun z => m (c.hidden_subset z))).trans (scope _ m)
  obtain ⟨e,φ,β,Q,G,f,T,r⟩ := n.moved scope' d.outside d.singles d.virtual
  exact ⟨root',ρ',Z,q,P₁,A₁,C,H,e,φ,β,Q,G,f,T,g,n,u,v,r⟩

end Wave

end NR53.Branched.UpperFile
