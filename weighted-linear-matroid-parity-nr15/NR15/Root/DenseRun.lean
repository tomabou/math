import NR15.Root.Allot

/-! The dense trial, including both setup and execution. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Chain
open NR53 NR15.Run Finset RangeCheck Many
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S : Finset I}
  {U : Bool → Finset ℕ} {k : Bool → ℕ} {r : Bool → Index}
  {d : Sides Bank}

  {x : Surface F} {δ : I → Finset I}

def funds (U : Bool → Finset ℕ) (k : Bool → ℕ) (r : Bool → Index) :=
  4*cells (U true) (k true+1) (r true) + 4*cells (U false) (k false+1) (r false)

abbrev TrialInput (F : Type) := (Surface F × ℕ) × Sides Bank
abbrev Stage (F : Type) := TrialInput F × View F × Mem Cell
abbrev Reported := Sides Bank × World

def feed (z : Stage F) :=
  let x := z.1.1.1
  (((cap x,(z.2.1,z.1.2)),World.init (Forest.zero,z.2.2) (listAll x)),
    fuel (cap x) z.1.1.2)
def Send : Row (Stage F) Reported := fun x y t =>
  1 ≤ t ∧ ∃ v d, Engine.run Many.probe (feed x) v d ∧ d ≤ t ∧
    y = (v.1.2.2,v.2)
def TrialStart : Row (TrialInput F) (Stage F) := fun x y t =>
  y.1 = x ∧ Frame x.1 y.2.1 t ∧ Fields x.1 y.2.2 t
def DenseRun : Row (TrialInput F) Reported :=
  fun x y t => ∃ z, TrialStart x z t ∧ Send z y t

theorem pay_start : Bill F (TrialStart (F:=F)) := by
  apply Bill.uniform
  intro I a b t h
  have x := Paid.input (F:=F) (a:=a) (T:=t)
  have g := x.fst.seq (pay_frame.paid (b:=fun i => (b i).2.1) fun i => (h i).2.1)
  have q := x.fst.seq (pay_fields.paid (b:=fun i => (b i).2.2) fun i => (h i).2.2)
  exact (x.pair (g.pair q)).congr (fun i => Prod.ext (h i).1.symm rfl)

theorem pay_send : Bill F (Send (F:=F)) := by
  apply Bill.uniform
  intro I a b t h
  choose v d p q r using fun i => (h i).2
  have g : Budget t := fun i => (h i).1
  have y := ((show Fixed F (feed (F:=F)) by circuit).paid a g).seq
    ((Many.pay_run.paid p).mono q)
  exact (y.fst.snd.snd.pair y.snd).congr (fun i => (r i).symm)

theorem pay_dense : Bill F (DenseRun (F:=F)) :=
  pay_start.chain pay_send (fun h => h)

theorem Prepared.run (p : Prepared K L e χ U k x δ) (a : ℕ)
    (h : banks x U d r) :
    ∃ y : Reported, ∃ q f c, banks x U y.1 q ∧
      DenseRun ((x,a),d) y (Engine.time (cap x) c) ∧
      Desk.Valid (trial K L χ x a) δ e y.2.1 f ∧
      World.Verdict (trial K L χ x a) e y.2 f ∧
      0 < c ∧ c + funds U k q ≤ 2*budget (cap x) (total x χ a) + funds U k r := by
  let B := budget (cap x) (total x χ a)
  let u := frame x a
  have f₁ : Many.cache u U (slices x) (u,d) (funds U k r) :=
    ⟨rfl,r,(bank_frame a).mpr h,(p.balance a).symm⟩
  have z := p.reserve a
  have v := p.bound (r:=r) a
  rw [p.balance] at v
  change B + funds U k r ≤ _ at v
  obtain ⟨⟨y,d'⟩,c,w,b,f,⟨rfl,q,s,hq⟩,l,m,t,g,e₁⟩ :=
    (p.setup a).supplies.initial (p.start a) f₁ p.size p.star
      (show Stack.Names e (listAll x) univ from p.all.1)
      (fun S h => by obtain ⟨i,d⟩ := h.1.1; exact ⟨i,mem_univ _,d⟩)
      (k:=fuel (cap x) a) (by
        change vault (cap x) (chargeAt x a) e id (dense x a) + _ + _ + _ ≤ _
        unfold B at v; omega)
  change b = Many.balance _ (frame x a) _ at hq
  rw [p.balance] at hq
  change b = funds U k q at hq
  change b+c ≤ vault (cap x) (chargeAt x a) e id (dense x a) + _ + _ + _ + _ at e₁
  refine ⟨(d',w),q,f,c+B,(bank_frame a).mp s,?_,m,t,by omega,?_⟩
  · have a₁ := Engine.time_pos (cap x) (by omega : 0 < c+B)
    have a₂ : 1+3*(listAll x).1 ≤ Engine.time (cap x) (c+B) := by
      rw [Engine.time]
      exact_mod_cast (show 1+3*(listAll x).1 ≤ ticks (cap x)*(c+B) from
        (show 1+3*(listAll x).1 ≤ c+B by
          unfold B; omega).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    refine ⟨(((x,a),d),u,records x a),
      ⟨rfl,⟨a₁,(show ((listAll x).1:ℝ) ≤ _ from ?_),rfl⟩,?_⟩,
        a₁,_,_,l,Engine.time_mono _ (Nat.le_add_right _ _),rfl⟩
    · linarith
    have v := p.fields a
    obtain ⟨w',z',d₁,u₁,h₁,t₁,v₁⟩ := v
    exact ⟨a₁,z',d₁,u₁,h₁,t₁,v₁.trans a₂⟩
  unfold B
  omega

end NR15.Root.DNS.Chain
