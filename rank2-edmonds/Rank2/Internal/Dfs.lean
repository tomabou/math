import Rank2.Internal.Highest

/-! One DFS transition. When the stack is empty, its source mask
contains every undiscovered vertex. Otherwise it contains just the
undiscovered out-neighbours of the vertex on top. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut.Scc

abbrev State (m : ℕ) := Both (Clock m) (Both (Mask m) (Mask m))
abbrev WithGraph (m : ℕ) := Both (Edges m) (State m)
abbrev WithTop (m : ℕ) := Both (WithGraph m) (Best m)
abbrev WithNext (m : ℕ) := Both (WithTop m) (Best m)

variable {m k : ℕ} {r : Fin m → ℕ} {S F : Set (Fin m)} {o x y : Fin m} {b d : Bool}
    {E : Fin m → Fin m → Prop} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}

def bits (E : Fin m → Fin m → Prop) (v : Fin m) := included {u | E v u}

def state (r : Fin m → ℕ) (S F : Set (Fin m)) : State m K :=
  (r,included S,included F)

def candidates (E : Fin m → Fin m → Prop) (S : Set (Fin m)) (b : Bool) (x : Fin m) :=
  {y | y ∉ S ∧ (b ≠ true ∨ E x y)}

theorem full_size (S : Set (Fin m)) (h : S.ncard = m) : S = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_contra hn
  exact (slots_lt hn).ne h

theorem History.done (h : History E S F r (2*m)) : Sequence E r := by
  have hs := slots_le S
  have hf := slots_le F
  have hh := h.count
  have he : S = Set.univ := full_size _ (by omega)
  have he' : F = Set.univ := full_size _ (by omega)
  rw [he,he'] at h
  exact h.result

theorem History.more (h : History E S F r k) (_hk : k < 2*m)
    (ht : Chosen r (S \ F) b x) (hd : Chosen r (candidates E S b x) true y) :
    History E (insert y S) F (Function.update r y k) (k+1) := by
  have hy := (hd.1 rfl).1
  apply h.push hy.1
  intro u hu
  cases b
  · rw [ht.2 rfl] at hu; exact False.elim hu
  · have hx := ht.1 rfl
    exact (h.stack _ hu _ hx.1 (hx.2 _ hu)).trans
      (Leads.edge (hy.2.resolve_left (not_not.mpr rfl)))

theorem History.less (h : History E S F r k) (_hk : k < 2*m)
    (ht : Chosen r (S \ F) b x) (hd : Chosen r (candidates E S b x) false y) :
    History E S (insert x F) (Function.update r x k) (k+1) := by
  have he := hd.2 rfl
  have hn (z) (hz : b ≠ true ∨ E x z) : z ∈ S := by
    by_contra hs
    have hh : z ∈ candidates E S b x := ⟨hs,hz⟩
    rw [he] at hh
    exact hh
  cases b
  · have hs := Set.eq_univ_of_forall (fun z => hn z (.inl (by decide)))
    have hf : S = F := Set.Subset.antisymm (fun z hz => by
      by_contra h'
      have hm : z ∈ S \ F := ⟨hz,h'⟩
      rw [ht.2 rfl] at hm
      exact hm) h.sub
    have hh := h.count
    rw [← hf,hs,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin] at hh
    omega
  · exact h.pop (ht.1 rfl) (fun z hz => hn z (.inr hz))

def top (o : Fin m) : Code (WithGraph m) (Best m) :=
  let r : Code (WithGraph m) (Clock m) := .seq .snd .fst
  let a : Code (WithGraph m) (Both (Mask m) (Mask m)) := .seq .snd .snd
  .seq (.pair r (difference (a.seq .fst) (a.seq .snd))) (best o m le_rfl)

theorem top_ok (g : Gauge K) (o : Fin m) (E : Fin m → Fin m → Prop)
    (r : Fin m → ℕ) (S F : Set (Fin m)) :
    ∃ b x, Chosen r (S \ F) b x ∧
      Cost g (top o) (bits E,state r S F) (b,x) (2+26*m) 0 := by
  have h := Peek.snd (A := Edges m) (B := State m) g (bits E) (state r S F)
  have hr := h.left.cost (h := 0) (fun _ => trivial)
  have hm := difference_ok (h.right.left.cost (low_mask g S)) (h.right.right.cost (low_mask g F))
  obtain ⟨b,x,hb,hc⟩ := choose_ok g r (S \ F) o
  exact ⟨b,x,hb,((hr.pair hm).seq hc).weaken (by omega) le_rfl⟩

def pick (o : Fin m) : Code (WithTop m) (Best m) :=
  let h : Code (WithTop m) (State m) := .seq .fst .snd
  let r := h.seq .fst
  let S := (h.seq .snd).seq .fst
  let b : Code (WithTop m) Flag := .seq .snd .fst
  let row : Code (WithTop m) (Mask m) := .read (.seq .fst .fst) (.seq .snd .snd)
  let M := Code.tab (fun i => Frag.both (Frag.opposite (S.atIdx i))
    (Frag.either (Frag.opposite b) (row.atIdx i)))
  .seq (.pair r M) (best o m le_rfl)

theorem pick_ok (g : Gauge K) (o : Fin m) (E : Fin m → Fin m → Prop)
    (r : Fin m → ℕ) (S F : Set (Fin m)) (b : Bool) (x : Fin m) :
    ∃ d y, Chosen r (candidates E S b x) d y ∧
      Cost g (pick o) ((bits E,state r S F),b,x) (d,y) (2+31*m) 0 := by
  have h := Peek.fst (A := WithGraph m) (B := Best m) g (bits E,state r S F) (b,x)
  have h' := Peek.snd (A := WithGraph m) (B := Best m) g (bits E,state r S F) (b,x)
  have hr := h.right.left.cost (h := 0) (fun _ => trivial)
  have hs := h.right.right.left.cost (low_mask g S)
  have hE := h.left.cost (h := 0) (fun _ _ => trivial)
  have hb := Tests.make (h'.left.cost (h := 0) trivial) (show b = true ↔ b = true from Iff.rfl)
  have he := hE.read (h'.right.cost (h := 0) trivial)
  have hc := tab_mask (S := candidates E S b x) (fun i =>
    (at_mask hs i).opposite.both (hb.opposite.either (Tests.make (he.get i)
      (mem_included {y | E x y} i))))
  obtain ⟨d,y,hd,hh⟩ := choose_ok g r (candidates E S b x) o
  exact ⟨d,y,hd,((hr.pair hc).seq hh).weaken (by omega) le_rfl⟩

end Rank2.Internal.Cut.Scc

