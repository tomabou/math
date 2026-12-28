import GMP.Queries.Keys.Expansion

/-!
# Applying one insertion or deletion to the comparison index

The only per-row loop is over the tags of a fixed test. No list
of registrations or list of matching keys is passed to the program.
-/

namespace GMP.Queries.Keys.Index

open GMP.Cost GMP.Structures GMP.Structures.Mutations

variable {X Y : Type} {T : Test X Y} {k : Format}
  {M h : ℕ} {rate : ℕ → ℕ}

abbrev State := ℕ × Buckets.State

def Stored (T : Test X Y) (M h : ℕ) (z : State) (s : Multiset (Row X)) :=
  z.1 = tags T h ∧ Buckets.Stores (M*tags T h) (tags T h) h z.2 (stock T h s)

def build (T : Test X Y) (a : ℕ × ℕ) : Run State :=
  Cost.bind (T.count a.2) fun n =>
  Cost.bind (Cost.mul a.1 n) fun b =>
  frame (frame Buckets.start) (n,(b,a.2),b,n)

def change (T : Test X Y) : Handler (Row X) State :=
  fun z =>
  frame (fan (emit T.row) (Buckets.editItem T.kind))
    (z.1.1,(z.1.1,z.2.1,(z.1.1,z.1.2.1.2),z.2.2),z.1.2)

def rateChange (k : Format) (rate : ℕ → ℕ) (h : ℕ) :=
  1 + rate h * ((rate h+5) + (Buckets.price k h+1) + 4)

theorem price_poly (k : Format) : Poly (Buckets.price k) :=
  ((Poly.const 24).add ((Poly.const 23).mul (Poly.arg.mul (.const k.width)))).add
    ((((Poly.const 19).mul Poly.arg).add (.const 2)).mul (.const k.width))

theorem change_poly (v : Poly rate) (k : Format) : Poly (rateChange k rate) :=
  (Poly.const 1).add (v.mul (((v.add (.const 5)).add ((price_poly k).add (.const 1))).add (.const 4)))

theorem build_checked (v : Fast T rate) : Checked Bit (build T) := by
  certify_cost [v.checked,Buckets.start_checked]

theorem change_checked (a : Scalar Bit X) (v : Fast T rate) : Checked Bit (change T) := by
  have b : Scalar Bit (Arg X) := by certify_cost
  have c : Scalar Bit (Buckets.Item T.kind) := .pair .index (.pair .index T.kind.scalar)
  change Checked Bit (change T)
  certify_cost [fan_checked b c (emit_checked a v.left.checked) (Buckets.edit_checked T.kind)]

theorem build_spec (v : Fast T rate) (M h : ℕ) :
    let z := build T (M,h)
    Stored T M h z.1 0 ∧ z.2 ≤ (M+1)*(35 + 18*rate h) := by
  have a := Buckets.start_spec (M*tags T h) (tags T h) h T.kind
  refine ⟨⟨rfl,rfl,[],by simp [stock],_,a.1⟩,?_⟩
  have num : tags T h ≤ rate h := (v.number h).1
  have work := (v.number h).2
  change (T.count h).2 + (1 + (Buckets.start (M*tags T h,tags T h)).2+1)+1 ≤ _
  have := Nat.mul_le_mul_left M num
  rw [Nat.succ_mul,Nat.mul_add]
  rw [Nat.mul_left_comm M 18]
  omega

theorem change_spec (v : Fast T rate) (M h : ℕ) :
    Supports (change T) (Legal M) (Stored T M h) (rateChange T.kind rate h) := by
  refine ⟨fun le g => g.shrink le,?_⟩
  rintro ⟨n,⟨b,d⟩,w⟩ s t ⟨on,x⟩ ⟨e,m⟩ ls lt op
  change n = tags T h at e
  have config : (b,d) = (M*tags T h,h) := m.1
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj config
  subst n
  have tm (i : ℕ) (hi : i < tags T d) :
      (emit T.row (i,(tags T d,d),x)).2 ≤ rate d+5 := by
    change (T.row ((d,i),x.2)).2 + (1+(1+0+1)+1)+1 ≤ _
    have e := (v.left.work _ _ hi x.2).2
    omega
  have p := (Buckets.edit_spec (M*tags T d) (tags T d) d T.kind).fanRun m
    (ls.stock v d) (lt.stock v d) (op.bind (events T d)) tm
  exact ⟨⟨rfl,p.1⟩,p.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (v.number d).1) _)⟩

end GMP.Queries.Keys.Index
