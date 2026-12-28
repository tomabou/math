import GMP.Queries.Keys.Buckets

/-!
# Registering keys

An insertion creates the path if necessary, then splices the
address after its header. A deletion only needs the address.
-/

namespace GMP.Queries.Keys.Buckets

open GMP.Cost GMP.Structures GMP.Structures.Mutations

abbrev Input (k : Format) := ((ℕ × ℕ) × Item k) × Data
abbrev Attach := ((ℕ × ℕ) × Rings.Data) × Trie.Position

def attach (z : Attach) : Run Data :=
  Cost.bind (Cost.add z.1.1.1 z.2.1) fun b =>
  let a := frame Rings.push (z.2.2,(b,z.1.1.2),z.1.2)
  ((a.1.1,a.1.2.2),a.2)

def insert (k : Format) (z : Input k) : Run Data :=
  Cost.bind (Cost.mul z.1.1.2 k.width) fun n =>
  Cost.bind (Cost.add z.1.2.2.1 1) fun i =>
  Cost.bind (frame reserve (((z.1.1.1,z.1.2.1),(true,z.1.1.2),z.1.2.2.2,i),n,z.2)) fun a =>
  Cost.bind (frame k.find ((a.1.1,a.2.2),(a.1.2.1,a.1.2.2.1),a.1.2.2.2,a.2.1)) attach

def erase (z : ℕ × Data) : Run Data :=
  let u := frame Rings.pop (z.2.1,z.1,z.2.2)
  ((u.1.1,u.1.2.2),u.2)

theorem erase_checked : Checked Bit erase := by certify_cost [Rings.pop_checked (F := Bit)]

theorem attach_checked : Checked Bit attach := by certify_cost [Rings.push_checked (F := Bit)]

theorem insert_checked (k : Format) : Checked Bit (insert k) := by
  have u := k.scalar
  change Checked Bit (insert k)
  certify_cost [reserve_checked,k.find_checked,attach_checked]

variable {M N h cap : ℕ} {k : Format} {s : Data} {l r : List (Item k)} {x : Item k}

def price (k : Format) (h : ℕ) := 24 + 23*(h*k.width) + (19*h+2)*k.width

theorem Spec.insert (a : Spec M N h cap s l)
    (small : x.1 < M) (tag : x.2.1 < N) (absent : x.1 ∉ l.map Prod.fst) :
    let z := Buckets.insert k (((M,h),x),s)
    Spec M N h (cap+h*k.width) z.1 (x::l) ∧ z.2 ≤ price k h := by
  let n := h*k.width
  let u := Buckets.reserve (n,s)
  have b := a.reserve n
  have v : Spec M N h (cap+n) u.1 l := b.1
  have root : x.2.1+1 ≤ u.1.1.1 := Nat.le_trans tag v.roots
  have room : u.1.1.1 + h*k.width ≤ cap+n :=
    Nat.add_le_add_right (b.2.1.le.trans a.valid.space) _
  let p := k.find (((true,h),x.2.2),x.2.1+1,u.1.1)
  have f := Format.find_spec (add := true) v.valid root (fun _ => Nat.succ_pos _) (fun _ => room) x.2.2
  have t : Trie.Traversed (cap+n) true u.1.1 (x.2.1+1) (k.path h x.2.2) p.1 := f.1
  have eq (y : Item k) (hy : y ∈ l) : name p.1.2 h y = name u.1.1 h y :=
    Format.stable v.valid t.ext (v.active y hy)
  have head : p.1.1 = name p.1.2 h x := t.whereAt
  have pos : 0 < name p.1.2 h x := head ▸ t.present rfl
  have bound : name p.1.2 h x < cap+n+1 := by
    rw [← head]
    exact Nat.lt_succ_of_le (Nat.le_trans (t.limit root) t.valid.space)
  have linked := (v.ring.rename eq).push_spec x small bound absent
  refine ⟨⟨Nat.le_trans v.roots t.ext.1,t.valid,?_,?_⟩,?_⟩
  · exact List.forall_mem_cons.mpr ⟨pos,fun y hy => (eq y hy).symm ▸ v.active y hy⟩
  · change Rings.Stored _ _ _ _ _ (Rings.push ((M+p.1.1,x.1),u.1.2)).1.2
    rw [head]
    exact linked.2
  · have uc : u.2 = 23*n+1 := b.2.2
    have pc : p.2+1 ≤ (19*h+2)*k.width := f.2
    change 1+(1+(u.2+(p.2+15+1)+1)+1)+1 ≤ price k h
    unfold price
    change _ ≤ 24 + 23*n + _
    omega

theorem Spec.erase (a : Spec M N h cap s (l++x::r)) :
    Spec M N h cap (Buckets.erase (x.1,s)).1 (l++r) := by
  refine ⟨a.roots,a.valid,?_,a.ring.pop_spec.2⟩
  intro y hy
  exact a.active y (List.mem_append.mpr ((List.mem_append.mp hy).imp_right (List.mem_cons_of_mem x)))

end GMP.Queries.Keys.Buckets
