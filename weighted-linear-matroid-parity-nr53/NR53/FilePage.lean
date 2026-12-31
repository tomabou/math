import NR53.FileRows

/-! Read and scatter the rows at the actual pivot indices with a linear charge per selected row. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {v : Addr} {l u : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}
variable {x : Tableau F} {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {B : Matrix (Fin n) (Fin n) F}
open Reader
local notation "rc" => (Sum.inl : Fin p → Name p S)
variable {m₀ : Bool} {t : Replace.Packet F} {y : Revision F}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
variable {I : Type*} {D : I → ℝ} {σ : ℝ} {y₀ : I → Revision F} {d₀ : I → ℕ}

theorem paid_gather (z : I → Flip.Packet F) (b : Budget D)
    (m : ∀ i, ((z i).2.1.1:ℝ) ≤ D i) (n : ∀ i, ((z i).1.1.1:ℝ) ≤ D i)
    (p : ∀ i, ((z i).2.1.1:ℝ) * (z i).1.1.1 ≤ D i) :
    Paid F z (fun i => gather (z i)) D := by
  have a := Fixed.var (F:=F) (X:=Flip.Packet F)
  have w := Fixed.var (F:=F) (X:=(Flip.Packet F × ℕ) × ℕ)
  have c := Flip.fixed_cell w.fst.fst.fst.fst
    (w.fst.fst.snd.fst.snd.get w.fst.snd) w.snd
  have h := Fixed.payRect a.snd.fst.fst a.fst.fst.fst c z b (fun i => ⟨m i,n i,p i⟩)
  exact (((a.snd.fst.paid z b).pair h).seq (Flip.paid_write _ b m))

theorem fieldsFit (hs : 2 ≤ σ) (g : Sized y d) :
    let c := revisionTime σ d y
    1 ≤ c ∧ (y.1.1.1:ℝ) ≤ c ∧ (y.1.1.2.1:ℝ) ≤ c ∧
    (y.1.1.2.2:ℝ) ≤ c ∧ (y.2.1.1:ℝ) ≤ c ∧
    ((Flip.build (instruction y)).2.1.1:ℝ) ≤ c ∧
    ((Flip.build (instruction y)).2.1.1:ℝ) * y.2.1.1 ≤ c := by
  have u := Flip.upper hs d y.1.1.2.2
  have l : (Flip.build (instruction y)).2.1.1 ≤ 2*d :=
    (le_max_left _ _).trans g.2.2
  have v : (Flip.build (instruction y)).2.1.1 ≤ y.2.1.1 :=
    (le_max_left _ _).trans g.2.1
  have z := WideChoice.cover (t:=y.1.1.2.2+1) (Nat.succ_pos (2*d)) hs
  have m : ((Flip.build (instruction y)).2.1.1:ℝ) * y.2.1.1 ≤ Flip.budget σ d y.1.1.2.2 :=
    le_trans (mul_le_mul (Nat.cast_le.mpr (l.trans (Nat.le_succ _)))
      (Nat.cast_le.mpr (g.1.trans_le (Nat.le_succ _))) (by positivity) (by positivity)) z
  have k := (Nat.cast_le (α:=ℝ)).mpr v
  rw [g.1] at k m
  simp only [revisionTime,g.1]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith [Nat.cast_nonneg (α:=ℝ) y.1.1.1,
    Nat.cast_nonneg (α:=ℝ) y.1.1.2.1,Nat.cast_nonneg (α:=ℝ) y.1.1.2.2]

/-! One charged transition produces both the revised tableau and the replacement packet. -/
abbrev ArchiveIn (F : Type) := Revision F × Replace.Packet F
abbrev ArchiveOut (F : Type) := Tableau F × Postorder.Result F

def compileJob (b : ArchiveIn F) := orderJob b.1 b.2
def transition (b : ArchiveIn F) : ArchiveOut F := (replace b.1,(compileJob b).output)

theorem pay_compile (a : I → ArchiveIn F) (hs : 2 ≤ σ)
    (g : ∀ i, Sized (a i).1 (d₀ i)) :
    Paid F a (fun i => compileJob (a i)) (fun i => revisionTime σ (d₀ i) (a i).1) := by
  let B := fun i => revisionTime σ (d₀ i) (a i).1
  have q (i) := fieldsFit hs (g i)
  have b : Budget B := fun i => (q i).1
  have e := Paid.input (F:=F) (a:=a) (T:=B)
  have f := e.fst.fst
  have t := e.snd
  have u := t.fst.pair ((f.fst.snd.snd.pair t.snd.fst.snd).pair t.snd.snd)
  have v (x : I → Switch) (r : ∀ i, (x i).1 = (a i).1.1.1) :=
    paid_bits F x b (fun i => by rw [r i]; exact (q i).2.1)
      (fun i => by rw [r i]; exact (q i).2.2.1)
      (fun i => by rw [r i]; exact (q i).2.2.2.1)
  have h := (f.fst.pair (f.snd.fst.pair
    (f.snd.snd.fst.pair (f.snd.snd.snd.fst.pair f.snd.snd.fst.snd)))).seq
    (v (fun i => realSwitch (a i).1.1) (fun _ => rfl))
  have m := e.fst.snd.fst.pair (f.seq (v _ (fun _ => rfl)))
  have n (i) := (q i).2.2.2.2.1
  have c (i) := (q i).2.2.2.2.2
  have l := m.seq (Flip.paid_build _ b n)
  exact u.pair (e.fst.snd.snd.pair (h.pair (l.seq
    (paid_gather _ b (fun i => (c i).1) n (fun i => (c i).2)))))

end NR53.Branched
