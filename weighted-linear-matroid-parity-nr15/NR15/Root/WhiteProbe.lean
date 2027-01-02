import NR15.Root.White

/-! A uniformly coded white scan with one-disagreement cutoff. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Spine
open NR53 NR15.Run Finset RangeCheck Chain
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S : Finset I}
  {U : Bool → Finset ℕ} {k : Bool → ℕ} {r : Bool → Index}
  {d : Many.Sides Bank} {x : Surface F} {δ : I → Finset I}

abbrev Test (F : Type) := (Surface F × Many.Sides Bank) × ℕ × ℕ
abbrev Out := Many.Sides Bank × Bool
def pair (z : Test F) := !Chain.col z.1.1 z.2.1 && !Chain.col z.1.1 z.2.2
def need (z : Test F) := pair z && light z.1.1 z.2.1 && light z.1.1 z.2.2
def simple (z : Test F) : Out := (z.1.2,pair z && !light z.1.1 z.2.2)
def ask (z : Test F) := (job z.1.1 z.2.1 z.2.2,z.1.2.2)
def receive (z : Test F) (w : Work) : Out := ((z.1.2.1,w.1),decide (w.2.2.1 = 0))

def Check : Row (Test F) Out :=
  Engine.Fork need
    (fun z y t => 1 ≤ t ∧ ∃ w c, RangeCheck.Scan (ask z) w c ∧ c ≤ t ∧ y = receive z w)
    (fun z y t => 1 ≤ t ∧ y = simple z)

theorem pay_check : Bill F (Check (F:=F)) := by
  refine Engine.fork (by circuit) ?_ (Bill.fit simple (by circuit) (fun h => ⟨h.2.symm,h.1⟩))
  apply Bill.uniform
  intro J a b T g
  choose w c p q y using fun i => (g i).2
  have t : Budget T := fun i => (g i).1
  have v := ((show Fixed F (ask (F:=F)) by circuit).paid a t).seq ((paid.paid p).mono q)
  exact ((Paid.input.pair v).thenFixed
    (show Fixed F (fun z : Test F × Work => receive z.1 z.2) by circuit) t).congr
      (fun i => (y i).symm)

theorem bypass (p : Prepared K L e χ U k x δ)
    (d : Many.Sides Bank) (h : need ((x,d),e i,e j) ≠ true) :
    (simple ((x,d),e i,e j)).2 = true ↔ Related K χ i j := by
  simp only [simple,pair,p.color,light,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,ne_eq,not_not]
  constructor
  · rintro ⟨⟨a,b⟩,u⟩
    exact ⟨a,b,0,fun l => by rw [(off_iff p b).mp u l,zero_mul]⟩
  rintro ⟨a,b,q,u⟩
  refine ⟨⟨a,b⟩,?_⟩
  by_cases l : first x (e i) = 0
  · exact (off_iff p b).mpr fun k => by rw [u,(off_iff p a).mp l k,mul_zero]
  by_contra g
  exact h (by simp [need,pair,light,p.color,a,b,l,g])

theorem must (p : Prepared K L e χ U k x δ)
    (h : need ((x,d),e i,e j) = true) :
    χ i = false ∧ χ j = false ∧ first x (e i) ≠ 0 ∧ first x (e j) ≠ 0 := by
  simpa [need,pair,light,p.color,and_assoc] using h

theorem ready (p : Prepared K L e χ U k x δ)
    (h : need ((x,d),e i,e j) = true) :
    Ready (job x (e i) (e j)) (Chain.grid x) (U false) (slices x false) := by
  obtain ⟨a,b,y,z⟩ := must p h
  have v := (p.valid false).loaded
  exact ⟨v.proper.valid,fun _ m => by
    rw [← (p.valid false).names.1]; exact v.norm m,
    show e i ∈ U false from a ▸ p.member i,show e j ∈ U false from b ▸ p.member j,
    div_ne_zero z y,p.width _⟩

theorem emits {z : Work} (p : Prepared K L e χ U k x δ)
    (h : need ((x,d),e i,e j) = true)
    (l : Emits 1 Stack.zero z.2.2
      (score (job x (e i) (e j)) (Chain.grid x) (slices x false) 1)) :
    z.2.2.1 = 0 ↔ Related K χ i j := by
  obtain ⟨a,b,y,w⟩ := must p h
  rw [relation p a b y w,← delta_empty]
  have u : slices x false 1 = (blackSet χ).image e := (p.valid false).loaded.root
  rw [← u]
  exact ⟨fun m => l.nothing (by decide) m,fun m => l.empty m⟩

end NR15.Root.DNS.Spine
