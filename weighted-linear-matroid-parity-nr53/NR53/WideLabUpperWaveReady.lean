import NR53.WideLabUpperPrunePay
import NR53.FilePage

/-! The physical old and new sheets are different arrays. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.UpperFile
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F]

section

abbrev Wave (F : Type) := (Tableau F × Replace.Packet F) ×
  (Mem ℕ × Mem Bool) × Mem Bool × Mem Bool

namespace Wave

abbrev Output (F : Type) := (Tableau F × Replace.Packet F) × Mem ℕ × Flip.Board F

variable (x : Wave F)

abbrev board : Flip.Board F := x.1.1.1
abbrev width := x.board.1
abbrev fee := x.1.1.2
abbrev old := x.1.2
abbrev owner := x.2.1.1
abbrev cut := x.2.1.2
abbrev live := x.2.2.1
abbrev units := x.2.2.2
abbrev nextLabels : Refill.Repoint.Input := (x.width,x.owner,x.cut,x.live)

def flips : Mem Bool := tab false x.width (fun i => if x.live i then true else x.units i)
def flipArg : Flip.Request F := (x.board,x.flips)
def job : Postorder.Job F :=
  (boundPacket x.width x.old,x.fee,x.live,gather (Flip.build x.flipArg))
def raised : Mem ℤ := tab 0 x.width (fun i => if x.flips i then 0 - x.fee i else x.fee i)
def sheet (h : Bool) : Flip.Board F := prune x.nextLabels (Flip.run x.flipArg) h
def answer : Output F :=
  (((x.sheet false,x.raised),x.job.refreshed),Refill.Repoint.labels x.nextLabels,x.sheet true)

end Wave

end

/-! An exposed exchange supplies exactly the selected rows and the session archive. -/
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

structure Ready (x : Wave F) (r : Bool) (c : Upper (Fin x.width))
    (root ρ : Fin x.width → Fin x.width) (π p : Fin x.width → ℤ) (s : Fin x.width → Bool)
    (P₀ : FamilyOut F (Fin x.width))
    (A₀ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F))
    (A : Form F (Fin x.width → F)) (Δ : Set (Fin x.width)) (W : List (Fin x.width)) : Prop where
  tape : Upper.Kept (orderTag x.width x.old).Known r 0 c ρ π p (signs s) P₀ A₀
  length : x.old.1 = c.nodes
  uniform : c.uniform (signs s)
  direct : Legal p (signs s) A
  openAt : Blank c.full A
  values : Flip.Encodes x.board (Spin.physical (forestForm A A₀)) s
  fees : ∀ i : Fin x.width, x.fee i.val = π i
  names : ∀ i : Fin x.width, x.owner i.val = (root i).val
  virtual : ∀ i : Fin x.width, x.cut i.val = true ↔ i ∈ c.hidden
  picks : ∀ i : Fin x.width, x.live i.val = true ↔ i ∈ Δ
  singles : ∀ i : Fin x.width, x.units i.val = true ↔ i ∈ W
  unique : W.Nodup
  outside : ∀ i ∈ W, i ∉ c.zone
  contained : Δ ⊆ c.zone
  fixed : ∀ i, root (root i) = root i
  labels : Refill.Labels root ρ c
  leaves : c.FitsLeaves π (signs s)
  lasting : c.Lasting ρ (signs s)

variable (d : Ready x r c root ρ π p s P₀ A₀ A Δ W)
include d

theorem Ready.mask (i : Fin x.width) : x.flips i.val = true ↔ i ∈ Δ ∨ i ∈ W := by
  rw [flips,tab_in _ _ i.isLt]
  split
  next h => exact iff_of_true rfl (.inl ((d.picks i).mp h))
  next h => exact (d.singles i).trans (or_iff_right (mt (d.picks i).mpr h)).symm

theorem Ready.attached :
    Upper.Attached x.job (Equiv.refl _) r c ρ π p (signs s) P₀ A₀ A Δ := by
  refine ⟨d.tape,d.length,⟨d.fees,d.picks,?_⟩,sign_odd _,d.uniform,d.direct,d.openAt⟩
  intro i h j
  let G := Flip.build x.flipArg
  have a : Lists x.flips x.width G.2.1 := enumerate_spec _ _
  obtain ⟨k,b,v⟩ := a.all i.val i.isLt ((d.mask i).mpr (.inl h))
  have u : j.val < G.1.1.1 := j.isLt
  change gather G i.val j.val = _
  rw [gather,← v,Flip.writes _ a.inject k b,page,rectangle_in _ b u,v]
  exact d.values.read i j

theorem Ready.marked (m : Exactly Δ c.zone Z) (i : Fin x.width) :
    x.flips i.val = true ↔ i ∈ Z++W := by
  rw [d.mask,List.mem_append,m i]
  exact or_congr (show i ∈ Δ ↔ i ∈ c.zone ∧ i ∈ Δ from ⟨fun h => ⟨d.contained h,h⟩,And.right⟩) Iff.rfl

end

/-! One concrete answer includes the corrected rectangle, names, prices and transported slots. -/
theorem orientation {n : ℕ} (s : Fin n → Bool) (U : List (Fin n)) :
    signs (switched s U) = twist U (signs s) := by
  funext i
  by_cases v : i ∈ U <;> cases h : s i <;> simp [signs,switched,twist,v,h]

structure Next (x : Wave F) (c : Upper (Fin x.width))
    (root' ρ' : Fin x.width → Fin x.width)
    (π q : Fin x.width → ℤ) (s : Fin x.width → Bool)
    (P₁ : FamilyOut F (Fin x.width))
    (A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F))
    (C H : Form F (Fin x.width → F)) : Prop where
  tape : Upper.Kept (orderTag x.width x.answer.1.2).Known true 0 c ρ' π q (signs s) P₁ A₁
  length : x.answer.1.2.1 = c.nodes
  display : Upper.Display true c ρ' π q (signs s) P₁ A₁ C
  uniform : c.uniform (signs s)
  clear : Flip.Encodes x.answer.1.1.1 (Spin.physical (forestForm C A₁)) s
  correction : Flip.Encodes x.answer.2.2 (Spin.physical H) s
  fees : leafFees x.width x.answer.1.1 = π
  prices : ∀ i ∈ c.zone, x.job.output.2.1 i.val = q i
  names : ∀ i : Fin x.width, x.answer.2.1 i.val = (root' i).val
  fixed : ∀ i, root' (root' i) = root' i
  labels : Refill.Labels root' ρ' c
  leaves : c.FitsLeaves π (signs s)
  lasting : c.Lasting ρ' (signs s)

/-! The selected exposure and its visible exchange use the same physical program. -/
section
variable (d : Ready x r c root ρ π p s P₀ A₀ A Δ W)

include d

theorem Ready.act (h₀ : P₀ w b t y) (a : w+weight p W = 0)
    (h : vac (A.C (term F W.reverse * t)) ≠ 0) (ch : Chose Δ c.zone A₀ t) :
    ∃ root' ρ' Z q P₁ A₁ C H,
      Upper.Installed (x.job.session (Equiv.refl (Fin x.width))) c ρ ρ' π p (signs s) A₀ A
        w b t Z W q P₁ A₁ C H ∧
      Next x c root' ρ' (twist (Z++W) π) q (switched s (Z++W)) P₁ A₁ C H ∧
      (∀ i, root (root' i) = root i) ∧ (∀ i ∉ c.hidden, root' i = root i) := by
  obtain ⟨ρ',Z,q,P₁,A₁,C,H,g,k,u⟩ := Upper.Attached.updated (I:=Fin x.width) d.attached d.unique d.outside h₀ a h ch
  have e := g.reversal
  have sel := e.mask ch
  have y₀ : Refill.Repoint.InputOK x.nextLabels root c Z := by
    refine ⟨rfl,d.fixed,d.names,d.virtual,?_⟩
    intro i
    exact (d.picks _).trans ((show i ∈ Δ ↔ i ∈ c.zone ∧ i ∈ Δ from
      ⟨fun h => ⟨d.contained h,h⟩,And.right⟩).trans (sel i).symm)
  obtain ⟨root',v,j,f,b,r⟩ := y₀.result d.labels e.changes d.tape.clean.build
  have flip : Flip.Correct x.flipArg (Spin.physical (forestForm A A₀)) s (Z++W) :=
    ⟨d.values,d.marked sel,e.nodup,e.regular⟩
  have out := Flip.correct flip e.pivoted ((H.plus (forestForm C A₁)).table_alt _)
  have p₁ := e.display
  have h₁ := e.residue
  have s₁ := e.uniform
  obtain ⟨lasting,fee⟩ := d.lasting.across d.leaves e.changes d.outside
  erw [← orientation s (Z++W)] at p₁ h₁ s₁ fee lasting k
  obtain ⟨m₁,m₂⟩ := separate d.labels y₀ p₁ h₁ out
  refine ⟨root',ρ',Z,q,P₁,A₁,C,H,g,⟨k,d.length,p₁,s₁,m₁,m₂,?_,u,j,f,v,fee,lasting⟩,b,r⟩
  funext i
  change x.raised i.val = _
  rw [raised,tab_in _ _ i.isLt]
  simp [d.marked sel,d.fees,twist]

end

/-! The selected rank is exactly the number of exposed, virtual and singleton coordinates. -/
abbrev current (x : Wave F) : Request F := (x.nextLabels,Flip.run x.flipArg)

abbrev height (x : Wave F) := Flip.height (Flip.build x.flipArg)

structure Capacity (x : Wave F) : Prop where
  old : x.job.shape.Sound
  room : x.height ≤ x.width
  same : x.current.2.1 = x.width
  rows : (visible x.current).1 ≤ x.height

theorem capacity (d : Ready x r c root ρ π p s P₀ A₀ A Δ W)
    (h₀ : P₀ w b t y) (a : w+weight p W = 0)
    (h : vac (A.C (term F W.reverse * t)) ≠ 0) (ch : Chose Δ c.zone A₀ t) :
    Capacity x ∧ ∃ Z, Exactly Δ c.zone Z ∧
      (Flip.build x.flipArg).2.1.1 = Z.length + W.length ∧
      x.height ≤ 3 * Fintype.card {i // s i = true} := by
  obtain ⟨ρ',Z,q,P₁,A₁,C,H,g,_,_⟩ := Upper.Attached.updated (I:=Fin x.width) d.attached d.unique d.outside h₀ a h ch
  have e := g.reversal
  have sel := e.mask ch
  have flip : Flip.Correct x.flipArg (Spin.physical (forestForm A A₀)) s (Z++W) :=
    ⟨d.values,d.marked sel,e.nodup,e.regular⟩
  have p := Flip.planned flip
  have out := Flip.correct flip e.pivoted ((H.plus (forestForm C A₁)).table_alt _)
  have z := Fintype.card_congr p.labels
  have y : Lists x.current.2.2.1 x.width (visible x.current) := by
    change Lists x.current.2.2.1 x.width (enumerate x.current.2.2.1 x.current.2.1)
    rw [show x.current.2.1 = x.width from out.size]
    exact enumerate_spec _ _
  have row := Fintype.card_congr ((Flip.ident y (P:=fun i => switched s (Z++W) i = true)
    (fun i => by rw [show x.current.2.2.1 i.val = switched s (Z++W) i from out.color i])).trans
    p.places.symm)
  rw [Fintype.card_fin,Fintype.card_fin] at row
  refine ⟨⟨d.attached.masks,p.sizes.1,out.size,row.le.trans (le_max_right _ _)⟩,Z,sel,?_,p.sizes.2⟩
  change Fintype.card (Fin (Flip.build x.flipArg).2.1.1) =
    Fintype.card {i // i ∈ Z++W} at z
  rw [Fintype.card_fin,Fintype.card_subtype] at z
  have w : (Finset.univ.filter (fun i => i ∈ Z++W)) = (Z++W).toFinset := by
    ext i
    simp
  rw [w,List.toFinset_card_of_nodup e.nodup,List.length_append] at z
  exact z

/-! Cost of gathering exactly the required old rows, switching fees and marking names. -/
section
variable {J : Type*} {T : J → ℝ} (a : J → Wave F) (b₀ : Budget T)
  (w₀ : ∀ i, ((a i).width:ℝ) ≤ T i)

include b₀ w₀

theorem paid_flipArg : Paid F a (fun i => (a i).flipArg) T := by
  have v := Fixed.var (F:=F) (X:=Wave F)
  have p := Fixed.var (F:=F) (X:=Wave F × ℕ)
  exact Paid.input.fst.fst.fst.pair (v.fst.fst.fst.fst.payTab (.bit false)
    ((p.fst.snd.snd.fst.get p.snd).branch (.bit true) (p.fst.snd.snd.snd.get p.snd)) a b₀ w₀)

theorem paid_raised : Paid F a (fun i => (a i).raised) T := by
  let y := fun i => (a i,(a i).flipArg)
  have h := Fixed.var (F:=F) (X:=Wave F × Flip.Request F)
  have v := Fixed.var (F:=F) (X:=(Wave F × Flip.Request F) × ℕ)
  have k := v.fst.fst.fst.fst.snd.get v.snd
  exact (Paid.input.pair (paid_flipArg a b₀ w₀)).seq
    (h.snd.fst.fst.payTab (.int 0)
      ((v.fst.snd.snd.get v.snd).branch ((Fixed.int 0).minus k) k) y b₀ w₀)

theorem paid_nextLabels : Paid F a (fun i => Refill.Repoint.labels (a i).nextLabels) T := by
  have v := Fixed.var (F:=F) (X:=Wave F)
  have p := v.fst.fst.fst.fst.pair (v.snd.fst.fst.pair
    (v.snd.fst.snd.pair v.snd.snd.fst))
  exact (p.paid a b₀).seq (Refill.Repoint.paid _ b₀ w₀)

variable (d : ∀ i, Capacity (a i)) (m : ∀ i, ((a i).height:ℝ)*(a i).width ≤ T i)
include d m

theorem paid_job : Paid F a (fun i => (a i).job) T := by
  have v := Fixed.var (F:=F) (X:=Wave F)
  have p := v.fst.snd
  have e := p.fst.pair ((v.fst.fst.fst.fst.pair p.snd.fst.snd).pair p.snd.snd)
  let y := fun i => (a i).flipArg
  have u (i) : (Flip.build (y i)).2.1.1 ≤ (a i).height := le_max_left _ _
  have g := paid_gather (F:=F) (fun i => Flip.build (y i)) b₀
    (fun i => le_trans (Nat.cast_le.mpr ((u i).trans (d i).room)) (w₀ i)) w₀
    (fun i => le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (u i))
      (Nat.cast_nonneg (a i).width)) (m i))
  exact (e.paid a b₀).pair
    (Paid.input.fst.fst.snd.pair (Paid.input.snd.snd.fst.pair
      ((paid_flipArg a b₀ w₀).seq ((Flip.paid_build y b₀ w₀).seq g))))

end

end Wave

end NR53.Branched.UpperFile
