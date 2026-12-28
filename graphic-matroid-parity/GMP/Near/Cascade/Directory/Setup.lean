import GMP.Near.Cascade.Directory.Tick

/-!
# Linear-time setup of the complete fractional cascade
-/

namespace GMP.Near.Cascade.Directory

open GMP.Cost GMP.Near.Fixed GMP.Near.Sample GMP.Reduction.ArrayCode

abbrev Step := ℕ → Context → State → Run State
abbrev Request := Context × Token

def limits (z : Context) := (z.M,z.L)

def allocate := Fixed.both (fun _ : Request => alloc 0 Merge.zero)
  (fun u : Request => alloc u.2.1 ((0,0) : Merge.Span))

def sweep (p : Step) (v : Request) :=
  Cost.bind (allocate v) fun a => loop v.2.2 (fun i => p i v.1) a

variable {F : Type} [Field F] [DecidableEq F]

def limitsFormula : Formula F limits := by fixed_formula

variable (F) in
def setup := Fixed.pass (limitsFormula (F := F)).run (sweep (body F))

theorem checkedAllocate : Checked F (fun z => keep z (allocate z)) :=
  Fixed.checkedBoth
    (.extend (.pair .index (.pair .index (.pair .index .index))) (.lit .index 0)
      (.lit (.pair .index (.pair .index (.pair .index .index))) Merge.zero))
    (.extend (.pair .index .index) (.fst (.snd .arg)) (.lit (.pair .index .index) _))

theorem checkedSweep {p : Step}
    (hp : Checked F (fun z : Call => keep z.2.1 (p z.1 z.2.1 z.2.2))) :
    Checked F (fun z => keep z (sweep p z)) := by
  have a : Move F (fun z : ℕ × Request × State => (z.2.1.2,z.1,z.2.1.1,z.2.2)) := by
    certify_cost
  have b : Move F (fun y : Token × Context × State => ((y.2.1,y.1),y.2.2)) := by
    certify_cost
  have work := checkedLoop (n := fun v : Request => v.2.2)
    (body := fun i z => p i z.1) (.snd (.snd .arg)) (.output (.input a (.frame hp)) b)
  exact .pipe checkedAllocate work

theorem checkedSetup : Checked F (fun z => keep z (setup F z)) :=
  checkedCompute limitsFormula (checkedSweep checkedBody)

variable {z : Context} {R K i C : ℕ} {p : Step}

theorem sweep_prefix (_h : Ready z R K)
    (hp : ∀ i w, i < z.L → Progress z K i w →
      let v := p i z w
      Progress z K (i+1) v.1 ∧ Paid C w v)
    (hi : i ≤ z.L) :
    let y := loop i (fun j => p j z) (start z)
    Progress z K i y.1 ∧ y.2 ≤ 1+C*(i+y.1.1.size) := by
  induction i with
  | zero =>
    refine ⟨initial z K,?_⟩
    simp [loop,loopFrom,start]
  | succ i ih =>
    obtain ⟨prev,cost⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨done,pay⟩ := hp i _ hi prev
    rw [loop_succ]
    dsimp only
    refine ⟨done,?_⟩
    unfold Paid at pay
    rw [Nat.mul_add] at cost
    rw [Nat.mul_succ] at pay
    rw [Nat.mul_add C (i+1),Nat.mul_succ]
    omega

theorem setup_count (h : Ready z R K) : z.L = 2*z.M := by
  rw [Context.L,Context.M,h.first.size,Nat.mul_assoc]

theorem setup_price {h : ℕ} (p : Step) (q : Formula F limits)
    (a : Ready z R K) (fee : (q.run z).2 ≤ h)
    (hp : ∀ i w, i < z.L → Progress z K i w →
      let v := p i z w
      Progress z K (i+1) v.1 ∧ Paid C w v) :
    let y := Fixed.pass q.run (sweep p) z
    Progress z K z.L y.1 ∧ y.2 ≤ (h+4*C+12)*(z.M+z.y.a.size+1) := by
  obtain ⟨done,cost⟩ := sweep_prefix a hp le_rfl
  have bound := done.linear a
  have init : allocate (z,limits z) = (start z,4+3*z.M) := by
    simp only [allocate,Fixed.both,Cost.bind,ret,alloc,start,limits,Array.replicate_zero]
    congr 1
    omega
  let L := z.M+z.y.a.size+1
  have hi := setup_count a
  have price := cost.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left C (show z.L+(loop z.L (fun j => p j z) (start z)).1.1.size ≤ 4*L by
      unfold L; omega)) _)
  rw [← Nat.mul_assoc,Nat.mul_comm C 4] at price
  have f' := Nat.mul_le_mul_left h (show 1 ≤ L by unfold L; omega)
  rw [Nat.mul_one] at f'
  simp only [Fixed.pass,Cost.bind,q.value,sweep,init]
  refine ⟨done,?_⟩
  change _ ≤ (h+4*C+12)*L
  rw [Nat.add_mul,Nat.add_mul]
  have big : z.M+1 ≤ L := by unfold L; omega
  change _ + (_ + (loop z.L (fun j => p j z) (start z)).2 + 1) + 1 ≤ _
  omega

theorem setup_spec (F : Type) [Field F] [DecidableEq F] :
    ∃ C : ℕ, ∀ z R K, Ready z R K →
      let y := setup F z
      Progress z K z.L y.1 ∧ y.2 ≤ C*(z.M+z.y.a.size+1) := by
  obtain ⟨A,bound⟩ := (limitsFormula (F := F)).bounded
  obtain ⟨C,run⟩ := body_spec F
  exact ⟨A+4*C+12,fun z R K ok => setup_price (body F) limitsFormula ok (bound _)
    (fun _ _ => run z R K _ _ ok)⟩

end GMP.Near.Cascade.Directory
