import Rank2.Index.Gate

/-! Extending a representative by one column. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Keys
open Matrix Run Code Polynomial Internal Local
variable {n d w u v h b m l r : ℕ} {K I J : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {P Q : ℕ[X]} {z : Fin d → K}

def base (i : Fin n) : Fin n := ⟨0,lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩

theorem base_eq (i j : Fin n) : base i = base j := Fin.ext rfl

omit [DecidableEq K] in
theorem change_cols {U V : Type} {L : Matrix I U K} {R : Matrix I V K}
    {p : I → K} {f : I → I} (h : Shape L p f) (hr : Share L R) : Shape R p f where
  zero i := (h.zero i).trans (hr.zero_row i)
  rel i j c hc := (hr i j c).symm.trans (h.rel _ _ _ hc)

def part (D : Matrix I J K) (l : List J) :=
  D.submatrix id (fun j : {j // j ∈ l} => j.val)

omit [DecidableEq K] in
theorem empty (D : Matrix (Fin n) J K) : Shape (part D []) (fun _ => 0) base where
  zero i := by simp [part]
  rel i j c _ := by simp [part,base_eq i j]

omit [DecidableEq K] in
theorem singleton (p : Fin n → K) : Shape (replicateCol Unit p) p base where
  zero i := by simp
  rel i j c _ := by simp [base_eq i j]

omit [DecidableEq K] in
theorem append (D : Matrix (Fin n) J K) (l : List J) (j : J) :
    Share (fromCols (part D l) (replicateCol Unit (D.col j))) (part D (j::l)) := by
  intro a b c
  simp only [part,Sum.forall,fromCols_apply_inl,fromCols_apply_inr,Matrix.submatrix_apply,
    id_eq,Matrix.replicateCol_apply,Subtype.forall,List.mem_cons]
  simp [Matrix.col,or_imp,forall_and,and_comm]

abbrev Main (d n : ℕ) (J : Type) := Both (Point d) (Mat (Fin n) J)
abbrev Memo (n : ℕ) := Both (Node n) (Dict n)
abbrev Loop (d n : ℕ) (J : Type) := Both (Main d n J) (Memo n)

variable [Fintype J] {D : Matrix (Fin n) J K} {p : Fin n → K}
    {f : Fin n → Fin n} {M : Fin n → Fin n → Fin n} {a : Fast.Labels d n}

def prepare (d n : ℕ) (j : J) : Code (Loop d n J) (Gate d n) :=
  .pair (.pair (.seq .fst .fst) (.seq .snd .snd))
    (.pair (.seq .snd .fst) (.pair
      (.tab fun i => atIdx (atIdx (.seq .fst .snd) i) j) (.tab fun i => .addr (base i))))

def advance (a : Fast.Labels d n) (j : J) : Code (Loop d n J) (Loop d n J) :=
  .pair .fst (.seq (prepare d n j) (gate a))

theorem advance_ok (ha : Fast.LabelsOK a w P) (hz : Stage.Alphabet g h z)
    (hD : Low g h (Mat (Fin n) J) D) (hp : Stage.Bounded g h p) (j : J)
    {l : List J} (hs : Shape (part D l) p f) :
    ∃ q k M', Cost g (advance a j) ((z,D),(p,f),M) ((z,D),(q,k),M') (n*95+2*w) (bump P n h)
      ∧ Shape (part D (j::l)) q k ∧ Stage.Bounded g h q := by
  let X : Loop d n J K := ((z,D),(p,f),M)
  have hf : Cost g (.fst : Code (Loop d n J) (Main d n J)) X (z,D) 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hz.2,hD⟩
  have ht : Cost g (.snd : Code (Loop d n J) (Memo n)) X ((p,f),M) 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,⟨hp,fun _ => trivial⟩,fun _ _ => trivial⟩
  have hc := Cost.table (fun i => (hf.right.get i).get j)
  have hb := Cost.table (fun i : Fin n => Cost.addr g X (base i))
  rw [Fintype.card_fin] at hc hb
  have hh : Cost g (prepare d n j) X ((z,M),(p,f),(D.col j),base) (n*9) h :=
    ((hf.left.pair ht.right).pair (ht.left.pair (hc.pair hb))).weaken (by omega) (by omega)
  have hu : Stage.Bounded g h (D.col j) := fun i => hD i j
  obtain ⟨k,M',hk,he,hl⟩ := gate_ok (L:=M) (f:=f) (t:=base) ha hz hp hu
  exact ⟨_,k,M',(hf.pair (hh.seq hk)).weaken (by omega) (by unfold bump; omega),
    change_cols (joined hs (singleton _) he) (append D l j),hl⟩

end Rank2.Keys
