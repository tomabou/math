import NR53.Machine
import Mathlib.Tactic.Ring

/-! Separate all work that depends on the price of an array read. Values and loop lengths stay fixed. -/
set_option autoImplicit false
namespace NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F]
namespace Scope
variable {S : Type}

def LinearTime (a : ℕ → X × ℕ) :=
  ∃ x u r, ∀ c, a c = (x,u+r*c)

theorem constant (x : X × ℕ) : LinearTime (fun _ => x) :=
  ⟨x.1,x.2,0,by simp⟩

theorem loop {f : ℕ → (X × ℕ) × S → S × ℕ}
    (p : ∀ x, LinearTime (fun c => f c x)) (x : X) (s : S) (n : ℕ) :
    LinearTime (fun c => iterations (f c) x s n) := by
  induction n with
  | zero => exact constant (s,1)
  | succ n ih =>
    obtain ⟨y,a,b,h⟩ := ih
    obtain ⟨z,d,e,g⟩ := p ((x,n),y)
    refine ⟨z,a+d+2,b+e,fun c => ?_⟩
    simp only [iterations,h,g]
    congr 1;ring

theorem half {f : ℕ → ℤ × S → S × ℕ}
    (p : ∀ x, LinearTime (fun c => f c x)) (t : ℤ) (s : S) :
    LinearTime (fun c => halvings (f c) t s) := by
  by_cases b : 2 ≤ t
  · obtain ⟨y,a,d,h⟩ := p (t,s)
    obtain ⟨z,e,k,g⟩ := half p (t/2) y
    refine ⟨z,4+a+e,d+k,fun c => ?_⟩
    dsimp only
    rw [halvings,ite_eq_left b]
    simp only [h,g]
    congr 1;ring
  exact ⟨s,3,0,fun c => by dsimp only;rw [halvings,ite_eq_right b];simp⟩
termination_by t.toNat
decreasing_by omega

/-! A recursive call and the subsequent joins visit exactly the same arguments after changing read costs. -/
section
variable {leaf : ℕ → X → Y × ℕ} {start : ℕ → X × ℕ → (ℕ × S) × ℕ}
    {child : ℕ → ((X × ℕ) × ℕ) × S → X × ℕ}
    {join : ℕ → (((X × ℕ) × ℕ) × S) × Y → S × ℕ}
    {finish : ℕ → (X × ℕ) × S → Y × ℕ}

theorem recursive (a : ∀ x, LinearTime (fun c => leaf c x))
    (b : ∀ x, LinearTime (fun c => start c x))
    (d : ∀ x, LinearTime (fun c => child c x))
    (e : ∀ x, LinearTime (fun c => join c x))
    (f : ∀ x, LinearTime (fun c => finish c x)) (k : ℕ) (x : X) :
    LinearTime (fun c => descend (leaf c) (start c) (child c) (join c) (finish c) k x) := by
  induction k generalizing x with
  | zero =>
    obtain ⟨y,r,t,h⟩ := a x
    refine ⟨y,r+1,t,fun c => ?_⟩
    simp only [descend,h]
    congr 1; ring
  | succ k ih =>
    let piece := fun c (z : ((X × ℕ) × ℕ) × S) =>
      let u := child c z
      let v := descend (leaf c) (start c) (child c) (join c) (finish c) k u.1
      let r := join c (z,v.1)
      (r.1,u.2+v.2+r.2)
    have l (z) : LinearTime (fun c => piece c z) := by
      obtain ⟨w,r,t,h⟩ := d z
      obtain ⟨y,o,p,q⟩ := ih w
      obtain ⟨s,i,j,g⟩ := e (z,y)
      refine ⟨s,r+o+i,t+p+j,fun c => ?_⟩
      simp only [piece,h,q,g]
      congr 1;ring
    obtain ⟨⟨v,s⟩,r,t,h⟩ := b (x,k)
    obtain ⟨u,i,j,g⟩ := loop (f:=piece) l (x,k) s v
    obtain ⟨y,o,p,q⟩ := f ((x,k),u)
    refine ⟨y,2+r+i+o,t+j+p,fun c => ?_⟩
    simp only [descend,h]
    unfold piece at g
    simp only [g,q]
    congr 1;ring

end

/-! Reading the output arrays has an affine cost too, including their allocation and all loop tests. -/
section

omit [Field F] [DecidableEq F] in
theorem Seal.exact_bill (b : Seal F X) (n : ℕ) :
    ∃ u r, ∀ c, b.bill c n = u+r*c := by
  induction b with
  | one a => exact ⟨0,0,fun _ => by simp [bill]⟩
  | vec a => exact ⟨a.size+2+n*3,n,fun _ => by rw [bill];ring⟩
  | pair a b ha hb =>
    obtain ⟨u,r,h⟩ := ha
    obtain ⟨v,s,g⟩ := hb
    exact ⟨u+v,r+s,fun c => by rw [bill,h,g];ring⟩

omit [Field F] [DecidableEq F] in
theorem Seal.at_one (b : Seal F X) (n : ℕ) :
    b.bill 1 n = b.charge n := by
  induction b with
  | pair a b ha hb => rw [bill,charge,ha,hb]
  | _ => rfl

theorem scoped_meter {p : ℕ → X × Sheets F → Y × ℕ}
    (h : ∀ x, LinearTime (fun c => p c x)) (a : ReaderChip F X)
    (b : Seal F Y) (x : (X × ℕ) × ℕ) :
    LinearTime (fun q => invoke q a b p x) := by
  obtain ⟨y,u,r,g⟩ := h (x.1.1,sheets a x.1.2 x.1.1)
  obtain ⟨v,s,l⟩ := b.exact_bill x.2
  refine ⟨b.copy x.2 y,u+v,(r+s)*(1+a.charge x.1.2),fun q => ?_⟩
  simp only [invoke,g,l]
  congr 1;ring

end

/-! Structural induction over every instruction, including nested blocks. Only the cost of reads changes. In particular the metering cannot affect branches or loop endpoints. -/
theorem single (p : Code F X Y) : p.metered 1 = p.run := by
  induction p with
  | pair a b ha hb | seq a b ha hb =>
      funext x; simp only [Code.metered,Code.run,ha,hb]
  | branch t a b ht ha hb =>
      funext x; simp only [Code.metered,Code.run,ht,ha,hb]
  | loop g h | halveLoop g h =>
      funext x; simp only [Code.metered,Code.run,h]
  | divide a b d e f ha hb hd he hf =>
      funext x; simp only [Code.metered,Code.run,ha,hb,hd,he,hf]
  | _ => funext x; rfl

theorem metered_trace (p : Code F X Y) (x : X) :
    LinearTime (fun c => p.metered c x) := by
  induction p with
  | seq a b ha hb =>
    obtain ⟨y,r,s,g⟩ := ha x
    obtain ⟨z,t,u,h⟩ := hb y
    refine ⟨z,r+t,s+u,fun c => ?_⟩
    simp only [Code.metered,g,h]
    congr 1;ring
  | pair a b ha hb =>
    obtain ⟨y,r,s,g⟩ := ha x
    obtain ⟨z,t,u,h⟩ := hb x
    refine ⟨(y,z),r+t,s+u,fun c => ?_⟩
    simp only [Code.metered,g,h]
    congr 1;ring
  | branch t a b ht ha hb =>
    obtain ⟨d,r,s,g⟩ := ht x
    obtain ⟨y,k,u,h⟩ := ha x
    obtain ⟨z,l,v,f⟩ := hb x
    cases d
    · refine ⟨z,r+1+l,s+v,fun c => ?_⟩
      simp only [Code.metered,g,h,f,Bool.false_eq_true,ite_false]
      congr 1;ring
    · refine ⟨y,r+1+k,s+u,fun c => ?_⟩
      simp only [Code.metered,g,h,f,ite_true]
      congr 1;ring
  | get => exact ⟨x.1 x.2,0,1,fun _ => by simp [Code.metered]⟩
  | loop g h => exact loop (f:=g.metered) h _ _ _
  | halveLoop g h => exact half (f:=g.metered) h _ _
  | divide a b d e f ha hb hd he hf =>
    exact recursive (leaf:=a.metered) (start:=b.metered) (child:=d.metered)
      (join:=e.metered) (finish:=f.metered) ha hb hd he hf _ _
  | scope a b g h => exact scoped_meter (p:=g.metered) h a b x
  | _ => exact constant _

/-! A scoped block has a unique execution. Its cost is the original cost plus the reader work for the actual read slots and all copied cells. -/
section
variable {a : ReaderChip F X} {b : Seal F Y} {p : Code F (X × Sheets F) Y}
  {x : X} {w n t : ℕ} {y : Y}

theorem reads (p : Code F X Y) (x : X) :
    ∃ r, r ≤ (p.run x).2 ∧ ∀ k,
      p.metered (1+k) x = ((p.run x).1,(p.run x).2+r*k) := by
  obtain ⟨y,u,r,g⟩ := metered_trace p x
  have e := g 1
  simp only [single,mul_one] at e
  rw [e]
  refine ⟨r,Nat.le_add_left _ _,fun k => ?_⟩
  simp only [g]; congr 1; ring

omit [Field F] [DecidableEq F] in
theorem Seal.exact (b : Seal F Y) (n : ℕ) :
    ∃ r, r ≤ b.charge n ∧ ∀ k, b.bill (1+k) n = b.charge n+r*k := by
  obtain ⟨u,r,g⟩ := b.exact_bill n
  have e := g 1
  rw [b.at_one,mul_one] at e
  rw [e]
  exact ⟨r,Nat.le_add_left _ _,fun _ => by rw [g];ring⟩

theorem exact_scope (a : ReaderChip F X) (b : Seal F Y) (n : ℕ)
    (h : Returns p (x,sheets a w x) y t) :
    ∃ r, r ≤ t+b.charge n ∧
      Returns (.scope a b p) ((x,w),n) (b.copy n y) (t+b.charge n+r*a.charge w) := by
  obtain ⟨r,h₁,g⟩ := reads p (x,sheets a w x)
  obtain ⟨s,h₂,e⟩ := b.exact n
  unfold Returns at h
  simp only [h] at h₁ g
  refine ⟨r+s,Nat.add_le_add h₁ h₂,?_⟩
  simp only [Returns,Code.run,invoke,one_mul,g,e]
  congr 1;ring

theorem scope_bound (a : ReaderChip F X) (b : Seal F Y) (n : ℕ)
    (h : Returns p (x,sheets a w x) y t) :
    ∃ t', Returns (.scope a b p) ((x,w),n) (b.copy n y) t' ∧
      t' ≤ (t+b.charge n)*(1+a.charge w) := by
  obtain ⟨r,v,e⟩ := exact_scope a b n h
  refine ⟨_,e,?_⟩
  rw [mul_add,mul_one]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ v) _

end

end Scope

end NR53
