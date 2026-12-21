import WLMI.Pairs.Radix

/-!
# Compiling a finite family of scalar expressions

The selector is an ordinary balanced comparison tree on the index.
It permits different expressions per wire. Only the branch actually
taken is charged, and every index comparison is included.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Weave
open Function Finset Model Model.Build WLMI.Flag
variable {K X Y Z W : Type} [Field K] [DecidableEq K] {l m n h t u v d : ℕ}

def dispatchCode (fallback : Cmd K (X × Fin n) Y) (c : Fin n → Cmd K X Y) (h a : ℕ) :
    Cmd K (X × Fin n) Y := by
  induction h generalizing a with
  | zero =>
    exact if ha : a < n then .seq (.atom .fst) (c ⟨a,ha⟩) else fallback
  | succ h ih =>
    let b : Build K (fun z : X × Fin n => decide (a+2^h ≤ z.2.val)) 11 :=
      natLE (natural _) ((atom .snd).seq (atom .val))
    exact .branch b.program (ih (a+2^h)) (ih a)

theorem dispatch_ok (fallback : Cmd K (X × Fin n) Y) (c : Fin n → Cmd K X Y) (h a : ℕ) :
    let p := dispatchCode fallback c h a
    ∀ x i, a ≤ i.val → i.val < a+2^h →
      (p.run (x,i)).1 = ((c i).run x).1 ∧
      (p.run (x,i)).2 ≤ ((c i).run x).2 + 14*h + 2 := by
  dsimp only
  induction h generalizing a with
  | zero =>
    by_cases ha : a < n
    · intro x i hlo hhi
      have h₀ : dispatchCode fallback c 0 a = .seq (.atom .fst) (c ⟨a,ha⟩) := by
        exact dite_eq_left ha
      rw [h₀]
      rw [show i = ⟨a,ha⟩ from Fin.ext (by simp; omega)]
      simp only [Cmd.run,addCost]
      have ht := (Atom.fst (K:=K) (X:=X) (Y:=Fin n)).ticks_le
      exact ⟨trivial,by omega⟩
    · intro _ i hi _; omega
  | succ h ih =>
    have hp := ih a
    have hq := ih (a+2^h)
    let b : Build K (fun z : X × Fin n => decide (a+2^h ≤ z.2.val)) 11 :=
      natLE (natural _) ((atom .snd).seq (atom .val))
    intro x i hlo hhi
    let p := dispatchCode fallback c h a
    let q := dispatchCode fallback c h (a+2^h)
    let u := (Cmd.branch b.program q p).run (x,i)
    change u.1 = _ ∧ u.2 ≤ _
    unfold u p q
    rw [pow_succ] at hhi
    simp only [Cmd.run,addCost,(b.spec (x,i)).1,decide_eq_true_eq]
    have hc := (b.spec (x,i)).2
    split
    · obtain ⟨he,ht⟩ := hq x i (by omega) (by omega)
      exact ⟨he,by omega⟩
    · obtain ⟨he,ht⟩ := hp x i hlo (by omega)
      exact ⟨he,by omega⟩

def staticY {f : X → Fin n → Y} (fallback : Cmd K (X × Fin n) Y) {b : Fin n → ℕ}
    (c : ∀ i, Build K (fun x => f x i) (b i)) :
    Build K f (1+(∑ i, b i)+n*(14*Nat.clog 2 n+5)) := by
  let p := dispatchCode fallback (fun i => (c i).program) (Nat.clog 2 n) 0
  refine ⟨.table n p,fun x => ?_⟩
  have hp (i : Fin n) := dispatch_ok fallback (fun i => (c i).program) (Nat.clog 2 n) 0 x i (Nat.zero_le _)
    (show i.val < 0+2^Nat.clog 2 n from by
      rw [zero_add]; exact i.isLt.trans_le (Nat.le_pow_clog (by decide) _))
  rw [Cmd.run]
  refine ⟨funext fun i => (hp i).1.trans ((c i).spec x).1,?_⟩
  change 1+∑ i, ((p.run (x,i)).2+3) ≤ _
  have hh : ∑ i, ((p.run (x,i)).2+3) ≤
      ∑ i, (b i+(14*Nat.clog 2 n+5)) := by
    apply sum_le_sum
    intro i _
    have h1 := (hp i).2
    have h2 := ((c i).spec x).2
    unfold p
    omega
  simp only [sum_add_distrib (f:=b),sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
  omega

def staticCode {f : X → Fin n → K} {b : Fin n → ℕ}
    (c : ∀ i, Build K (fun x => f x i) (b i)) :
    Build K f (1+(∑ i, b i)+n*(14*Nat.clog 2 n+5)) := staticY (.atom .kzero) c

def staticWith {f : X → Fin n → Y} (fallback : Cmd K (X × Fin n) Y)
    (c : ∀ i, Build K (fun x => f x i) t) :
    Build K f (1+n*(t+14*Nat.clog 2 n+5)) := by
  apply Build.limit (staticY (b:=fun _ => t) fallback c)
  simp; ring_nf; omega

def static {f : X → Fin n → K} (c : ∀ i, Build K (fun x => f x i) t) :
    Build K f (1+n*(t+14*Nat.clog 2 n+5)) := by
  apply Build.limit (staticCode (b:=fun _ => t) c)
  simp; ring_nf; omega

end WLMI.Weave
