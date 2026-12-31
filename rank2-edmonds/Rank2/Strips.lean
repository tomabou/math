import Rank2.Gauss

/-! Block a long dimension, with explicit access, reconstruction and
transposition costs. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.MM
open Matrix Run Code

variable {I J S K : Type} [Fintype I] [Fintype J] [Fintype S]
  [Field K] {b c n k w H : ℕ} {d e : K} {g : Gauge K}
open scoped Matrix

def pieces (p : Product (Fin n) J S) (k : ℕ) : Product (Fin k × Fin n) J S :=
  (.tab (fun a => call p (.tab fun i => atIdx .fst (a,i)) .snd) :
    Code (Args (Fin k × Fin n) J S) (Table (Fin k) (Mat (Fin n) J))).seq
      (.tab fun i => atIdx (atIdx .arg i.1) i.2)

omit [Fintype J] in
theorem pieces_ok {p : Product (Fin n) J S} (hp : Valid p w H) (k : ℕ) :
    Valid (pieces p k) (k*(n*4+w+2)+k*n*6) H := by
  intro K _ _ g d e b c A B ha hb
  let X := Args (Fin k × Fin n) J S
  let f := fun (a : Fin k) (i : Fin n) => (a,i)
  let D := fun a => A.submatrix (f a) id
  let q := fun a => (call p (.tab fun i => atIdx .fst (a,i)) .snd : Code X _)
  have h₀ : Meets ((.fst : Code X (Mat (Fin k × Fin n) S)).run (height g) (A,B)) A 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₁ : Meets ((.snd : Code X (Mat S J)).run (height g) (A,B)) B 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hr (a : Fin k) :
      Meets ((q a).run (height g) (A,B)) (D a*B) (n*4+w) (b+c+H+2) ∧
      Panel g (d*e) (b+c+H) (D a*B) := by
    have hd : Panel g d b (D a) := ⟨ha.pos,ha.bound,fun _ _ => ha.entry _ _⟩
    obtain ⟨hw,ht⟩ := hp K g hd hb
    have hm := Code.tab_meets (fun i => atIdx_meets (f a i) h₀)
    rw [Fintype.card_fin] at hm
    exact ⟨(call_meets hm h₁ hw).weaken le_rfl (by omega),ht⟩
  have he (a : Fin k) (i : Fin n) (j : J) : (D a*B) i j = (A*B) (a,i) j := by
    simp [D,f,Matrix.mul_apply]
  constructor
  · have hh := Code.tab_meets (fun a => (hr a).1)
    let W := Table (Fin k) (Mat (Fin n) J)
    have hm (i : Fin k × Fin n) : Meets ((atIdx (atIdx .arg i.1) i.2 :
        Code W (Table J Scalar)).run (height g) (fun a => D a*B))
        ((A*B) i) 4 0 := ⟨funext (he i.1 i.2),le_rfl,le_rfl⟩
    have hs := seq_meets hh (Code.tab_meets hm)
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hs
    exact hs.weaken le_rfl (by omega)
  · have hd₀ := mul_ne_zero ha.pos hb.pos
    have hd₁ : ValidScale g (b+c+H) (d*e) :=
      (ha.bound.mul hb.bound).mono (Nat.le_add_right ..)
    refine ⟨hd₀,hd₁,?_⟩
    rintro ⟨a,i⟩ j
    rw [← he]
    exact (hr a).2.entry i j

def swap (p : Product I J S) : Product J I S :=
  (call p (.seq .snd .tr) (.seq .fst .tr) : Code (Args J I S) _).seq .tr

theorem tr_cost [DecidableEq K] (g : Gauge K) (A : Matrix I J K) :
    Reads g Code.tr A Aᵀ (matCost (Fintype.card J) (Fintype.card I) 4) 0 := by
  have hp : Reads g Code.arg A A 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact Code.matrix_meets (M:=Aᵀ) (f:=fun i j => get .arg j i)
    (fun i j => get_meets j i hp)

theorem swap_ok {p : Product I J S} (hp : Valid p w H) :
    Valid (swap p) (matCost (Fintype.card I) (Fintype.card S) 4 +
      matCost (Fintype.card S) (Fintype.card J) 4 + w +
      matCost (Fintype.card J) (Fintype.card I) 4) H := by
  intro K _ _ g d e b c A B ha hb
  have h₀ : Reads g (.fst : Code (Args J I S) _) (A,B) A 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₁ : Reads g (.snd : Code (Args J I S) _) (A,B) B 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ha' : Panel g d b Aᵀ := ⟨ha.pos,ha.bound,fun _ _ => ha.entry _ _⟩
  have hb' : Panel g e c Bᵀ := ⟨hb.pos,hb.bound,fun _ _ => hb.entry _ _⟩
  obtain ⟨hm,hp'⟩ := hp K g hb' ha'
  rw [← Matrix.transpose_mul,Nat.add_comm c b] at hm hp'
  rw [mul_comm e d] at hp'
  have hc := tr_cost g (A*B)ᵀ
  rw [Matrix.transpose_transpose] at hc
  have hr := seq_meets (call_meets (seq_meets h₁ (tr_cost g B)) (seq_meets h₀ (tr_cost g A)) hm) hc
  exact ⟨hr.weaken (by omega) (by omega),hp'.pos,hp'.bound,fun i j => hp'.entry j i⟩

end Rank2.MM
