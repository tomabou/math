import Rank2.UniformMM.Block
import Rank2.Power

/-! A complete level, including product scheduling. -/
set_option autoImplicit false
namespace Rank2.UniformMM
open MM.Formula Emission

variable {i j k r h w q L b c H t : ℕ}
  {K : Type} [Field K] [DecidableEq K] {g : Gauge K}

def scalar : Product 1 1 1 := matrix fun _ _ =>
  op .mul (fst.get 0 0) (snd.get 0 0)

theorem scalar_valid : MM.Valid scalar.code 13 0 := by
  intro K _ _ g d e b c A B ha hb
  have hA : Reads g (.fst : Code (MM.Args (Fin 1) (Fin 1) (Fin 1)) _) (A,B) A 0 (b+2) :=
    ⟨rfl,le_rfl,Nat.zero_le _⟩
  have hB : Reads g (.snd : Code (MM.Args (Fin 1) (Fin 1) (Fin 1)) _) (A,B) B 0 (c+2) :=
    ⟨rfl,le_rfl,Nat.zero_le _⟩
  have h := (Code.get_computes 0 0 hA ha).mul (Code.get_computes 0 0 hB hb)
  unfold scalar
  rw [code_matrix, Nat.add_zero, show 13 = Code.matCost 1 1 9 by rfl, gridCost]
  apply Code.matrix_computes h.2.1 h.2.2.1
  intro u v
  have hu := Subsingleton.elim u 0
  have hv := Subsingleton.elim v 0
  subst u v
  simpa only [Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero,
    code_op, code_get, code_fst, code_snd, Code.mul] using! h

def block (F : Rules i j k r) (p : Product h w q) (l : Fin r) :
    Emit (Input (i*h) (j*w) (k*q)) (Grid h w) :=
  (pair (blend F.a l fst) (blend F.b l snd)).seq p

def level (F : Rules i j k r) (p : Product h w q) : Product (i*h) (j*w) (k*q) :=
  (tab (block F p)).seq (assemble F.c h w)

variable {F : MM.Formula i j k r} {p : Product h w q}

theorem block_meets {d e} (hf : F.Bounded L) (hp : MM.Valid p.code t H) (l : Fin r)
    {A : Matrix (Fin (i*h)) (Fin (k*q)) K} {B : Matrix (Fin (k*q)) (Fin (j*w)) K}
    (ha : Panel g d b A) (hb : Panel g e c B) :
    Reads g (block (freeze F) p l).code (A,B)
      (mix (F.a l) (tiles A) * mix (F.b l) (tiles B))
      (oneWork i j k L h w q t) (b+c+oneHeight i j k L H+2) ∧
    Panel g (d*e) (b+c+oneHeight i j k L H)
      (mix (F.a l) (tiles A) * mix (F.b l) (tiles B)) := by
  let W := Input (i*h) (j*w) (k*q)
  have hA : Reads g (fst.code : Code W.w _) (A,B) A 0 (b+2) :=
    ⟨rfl,le_rfl,Nat.zero_le _⟩
  have hB : Reads g (snd.code : Code W.w _) (A,B) B 0 (c+2) :=
    ⟨rfl,le_rfl,Nat.zero_le _⟩
  have hu := blend_meets (T := table F.a) (l := l) (p := fst) (L := L)
    (by rw [read_table]; exact hf.1 l) hA ha
  have hv := blend_meets (T := table F.b) (l := l) (p := snd) (L := L)
    (by rw [read_table]; exact hf.2.1 l) hB hb
  rw [read_table] at hu hv
  obtain ⟨hm,hmm⟩ := hp _ g hu.2 hv.2
  refine ⟨?_,hmm.mono (by unfold oneHeight; omega)⟩
  rw [block, code_seq, code_pair]
  exact (Code.seq_meets (Code.pair_meets hu.1 hv.1) hm).weaken le_rfl
    (by unfold oneHeight; omega)

theorem level_valid (hf : F.Bounded L) (hr : 0 < r) (hp : MM.Valid p.code t H) :
    MM.Valid (level (freeze F) p).code (expandWork i j k r L h w q t)
      (H+extra i j k r L) := by
  intro K _ _ g d e b c A B ha hb
  have hl := fun l => block_meets hf hp l ha hb
  let P := fun l => mix (F.a l) (tiles A) * mix (F.b l) (tiles B)
  obtain ⟨hu,hm⟩ := assemble_meets (T := table F.c) (F := F) (P := P) hr (read_table _)
    hf.2.2 (fun l => (hl l).2)
  have hh := Code.tab_meets (p := fun l => (block (freeze F) p l).code)
    (v := fun l a b => P l a b) (fun l => (hl l).1)
  rw [Fintype.card_fin] at hh
  have eq : flat (F.join P) = A*B := by
    unfold P
    rw [F.multiply, flat_mul]
  rw [eq] at hu hm
  refine ⟨?_, hm.mono (by unfold extra oneHeight; omega)⟩
  rw [level, code_seq, code_tab]
  exact (Code.seq_meets hh hu).weaken le_rfl (by unfold extra oneHeight; omega)

end Rank2.UniformMM
