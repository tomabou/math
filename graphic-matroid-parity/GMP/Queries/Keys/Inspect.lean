import GMP.Queries.Keys.Register

/-!
# Finding a representative of one key

An empty list points to its own header. The header at null has no
registered items. The predicate below specifies both failure and
the actual returned address on success.
-/

namespace GMP.Queries.Keys.Buckets

open GMP.Cost GMP.Structures GMP.Structures.Mutations

abbrev Query (k : Format) := ((ℕ × ℕ × ℕ) × k.Data) × Data

def fetch (s : (ℕ × Rings.Data) × Trie.Position) : Run (Data × Maybe ℕ) :=
  Cost.bind (Cost.add s.1.1 s.2.1) fun r =>
  Cost.bind (Cost.read s.1.2.1 r 0) fun a =>
  Cost.bind (Cost.lt a s.1.1) fun ok =>
  ret ((s.2.2,s.1.2),ok,a)

def inspect (k : Format) (s : Query k) : Run (Data × Maybe ℕ) :=
  Cost.bind (Cost.add s.1.1.2.2 1) fun r =>
  Cost.bind (frame k.find ((s.1.1.1,s.2.2),((false,s.1.1.2.1),s.1.2),r,s.2.1)) fetch

theorem fetch_checked : Checked Bit fetch := by certify_cost

theorem inspect_checked (k : Format) : Checked Bit (inspect k) := by
  have a := k.scalar
  change Checked Bit (inspect k)
  certify_cost [k.find_checked,fetch_checked]

variable {M N h cap i : ℕ} {k : Format} {s : Data} {l : List (Item k)} {x : k.Data}

def Answers (p : ℕ → Prop) (u : Maybe ℕ) :=
  (u.1 = true → p u.2) ∧ ((∃ a, p a) → u.1 = true)

theorem Answers.equiv {p q : ℕ → Prop} {u : Maybe ℕ} (a : Answers p u)
    (he : ∀ i, p i ↔ q i) : Answers q u :=
  ⟨fun h => (he _).mp (a.1 h),fun ⟨i,h⟩ => a.2 ⟨i,(he _).mpr h⟩⟩

theorem Spec.group_iff (v : Spec M N h cap s l) (a : ℕ)
    (small : ∀ y ∈ l, Format.Within h k y.2.2) (q : Format.Within h k x) :
    a ∈ Rings.group Prod.fst (name s.1 h) l (Format.number s.1 h i x) ↔
    (a,i,x) ∈ l := by
  simp only [Rings.group,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨y,⟨hy,e⟩,rfl⟩
    obtain ⟨r,u⟩ := Format.distinct v.valid (small _ hy) q (v.active _ hy) e
    rw [← r,← u]
    exact hy
  · intro hy
    exact ⟨_,⟨hy,rfl⟩,rfl⟩

theorem Spec.inspect (v : Spec M N h cap s l) (tag : i < N)
    (small : ∀ y ∈ l, Format.Within h k y.2.2) (q : Format.Within h k x) :
    let z := Buckets.inspect k (((M,h,i),x),s)
    z.1.1 = s ∧ Answers (fun a => (a,i,x) ∈ l) z.1.2 ∧ z.2 ≤ price k h := by
  let p := k.find (((false,h),x),i+1,s.1)
  have root : i+1 ≤ s.1.1 := Nat.le_trans tag v.roots
  have f := Format.find_spec (h := h) (add := false) v.valid root (by simp) (by simp) x
  have t : Trie.Traversed cap false s.1 (i+1) (k.path h x) p.1 := f.1
  have eq : p.1.2 = s.1 := t.unchanged rfl
  have e : p.1.1 = Format.number s.1 h i x := by rw [t.whereAt,eq]; rfl
  have bound : p.1.1 < cap+1 := Nat.lt_succ_of_le ((t.limit root).trans t.valid.space)
  refine ⟨Prod.ext eq rfl,?_,?_⟩
  · let a := Rings.atIndex s.2.1 (M+p.1.1)
    change Answers _ (decide (a < M),a)
    obtain ⟨σ,r,g⟩ := v.ring.linked
    let l' := Rings.group Prod.fst (name s.1 h) l p.1.1
    have w : a = l'.head?.getD (M+p.1.1) :=
      (r.left.2 _ (by omega)).trans (g.bucket _ bound).head
    apply Answers.equiv (p := fun j => j ∈ l')
    · rw [w]
      have sub : l' ⊆ l.map Prod.fst := Rings.group_sub.subset
      revert sub
      cases l' with
      | nil => simp [Answers]
      | cons a t =>
        intro sub
        have := g.slots (sub List.mem_cons_self)
        simp [Answers,this]
    intro j
    unfold l'
    rw [e]
    exact v.group_iff j small q
  · have b : p.2+1 ≤ (19*h+2)*k.width := f.2
    change 1+(p.2+6+1)+1 ≤ price k h
    unfold price
    omega

end GMP.Queries.Keys.Buckets
