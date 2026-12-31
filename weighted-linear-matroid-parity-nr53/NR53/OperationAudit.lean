import NR53.ViewCert
import NR53.DelayPaced
import NR53.Budget

/-!
局所表の各成分を基本命令で計算し、読取り式に対する料金で実行時間を抑える。
さらに、読取りの追加料金を含む実行時間を一つの定数倍にまとめる。
-/
set_option autoImplicit false

namespace NR53.Chip

variable {F X Y : Type} [Field F] [DecidableEq F]

def term (p : Code F ((X × ℕ) × ℕ) F) : Code F (((X × ℕ) × ℕ) × F) F :=
  let k : Code F ((X × ℕ) × ℕ) ((X × ℕ) × ℕ) :=
    .pair (.pair (.seq .fst .fst) .snd) (.seq .fst .snd)
  .seq (.pair .snd (.seq .fst (.seq k p))) .add

def sigma (p : Code F ((X × ℕ) × ℕ) F) : Code F (X × ℕ) F :=
  .seq (.pair (.pair .id .snd) (.lit 0)) (.loop (term p))

def code : {A B : Type} → Chip F A B → Code F (A × ℕ) B
  | _,_,.var => .fst
  | _,_,.left => .seq .fst .fst
  | _,_,.right => .seq .fst .snd
  | _,_,.seq a b => .seq (.pair a.code .snd) b.code
  | _,_,.pair a b => .pair a.code b.code
  | _,_,.pick => .seq .fst (.branch .fst (.seq .snd .fst) (.seq .snd .snd))
  | _,_,.num a => .num a
  | _,_,.int a => .int a
  | _,_,.lit a => .lit a
  | _,_,.bit a => .bit a
  | _,_,.read => .seq .fst .get
  | _,_,.plus => .seq .fst .add
  | _,_,.minus => .seq .fst .sub
  | _,_,.product => .seq .fst .mul
  | _,_,.invMul => .seq .fst .divSafe
  | _,_,.zeroTest => .seq .fst .isZero
  | _,_,.sumInt => .seq .fst .plus
  | _,_,.sameInt => .seq .fst (.branch .le (.seq (.pair .snd .fst) .le) (.bit false))
  | _,_,.less => .seq .fst .lt
  | _,_,.sameNat => .seq .fst .eq
  | _,_,.inc => .seq .fst .inc
  | _,_,.dec => .seq .fst .dec
  | _,_,.total a => sigma a.code

def Realized (a : Chip F X Y) :=
  ∀ x w, (a.code.run (x,w)).1 = a.eval w x ∧ (a.code.run (x,w)).2 ≤ a.charge w

theorem realized_sum {a : Chip F (X × ℕ) F} (g : Realized a) : Realized a.total := by
  intro x w
  let u := linearSum (fun i => a.eval w (x,i))
  have y := iterations_bound (term a.code).run (x,w) u (a.charge w+1) w (by
    intro i _
    simp only [term,Code.run,u,linearSum,(g (x,i) w).1,Nat.zero_add,Nat.add_zero,true_and]
    exact Nat.add_le_add_right (g _ _).2 _)
  simp only [code,sigma,Code.run,eval,charge,Nat.zero_add]
  exact ⟨y.1,(Nat.add_le_add_left y.2 _).trans_eq (by ring)⟩

/-- 任意の読取り式について、値が一致し、算定された時間内に計算が終わる。 -/
theorem realized (a : Chip F X Y) : a.Realized := by
  induction a with
  | total _ h => exact realized_sum h
  | seq a b ha hb =>
    intro x w
    simp only [code,Code.run,charge,eval,Nat.add_zero,(ha x w).1,(hb _ w).1,true_and]
    exact Nat.add_le_add (ha x w).2 (hb _ w).2
  | pair a b ha hb =>
    intro x w
    simp only [code,Code.run,charge,eval,(ha x w).1,(hb x w).1,true_and]
    exact Nat.add_le_add (ha x w).2 (hb x w).2
  | pick =>
    intro x w
    cases h : x.1 <;> simp [code,Code.run,charge,eval,h]
  | sameInt =>
    rintro ⟨x,y⟩ w
    by_cases b : x ≤ y
    · have l : y ≤ x ↔ x = y := by omega
      simp [code,Code.run,charge,eval,b,l]
    · have l : x ≠ y := by omega
      simp [code,Code.run,charge,eval,b,l]
  | invMul =>
    intro x w
    by_cases h : x.2 = 0 <;> simp [code,Code.run,charge,eval,h]
  | _ => intro x w; exact ⟨rfl,le_rfl⟩

end NR53.Chip

namespace NR53

variable {F X Y : Type} [Field F] [DecidableEq F] {I : Type*}
  {a : I → X} {b : I → Y} {Q : I → ℕ} {T : I → ℝ}

/-- 初期の追加料金を零とし、定数をまとめた時間上界と実行結果の一意性を得る。 -/
theorem Paced.gross (h : Paced F a b T Q) (l : Budget T) :
    ∃ (p : Flow F X Y) (C : ℕ), 0 < C ∧ ∀ i, ∃! z : Y × ℕ,
      p.Returns (a i) z.1 z.2 ∧ z.1 = b i ∧ (z.2:ℝ) ≤ C*(T i*(1+(Q i:ℝ))) := by
  obtain ⟨p,C,D,r⟩ := h.result
  refine ⟨p,(C+1)*(D+1),by positivity,fun i => ?_⟩
  obtain ⟨z,⟨u,e,k⟩,_⟩ := r i
  refine ⟨z,⟨u,e,k.trans ?_⟩,fun _ g => Prod.ext (Flow.unique g.1 u).1 (Flow.unique g.1 u).2⟩
  have t := l.nonneg i
  push_cast
  rw [show ((C:ℝ)+1)*(D+1)*(T i*(1+(Q i:ℝ))) =
    (C+1)*T i*((D+1)*(1+(Q i:ℝ))) by ring]
  have q : 1+(D:ℝ)*Q i ≤ (D+1)*(1+(Q i:ℝ)) := by
    nlinarith [Nat.cast_nonneg (α:=ℝ) D,Nat.cast_nonneg (α:=ℝ) (Q i)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by simp) t) q (by positivity) (by positivity)

end NR53

namespace NR53.Chip
variable {F X Y : Type} [Field F] [DecidableEq F]

/-- A read slot in a scoped block covers a lookup and the entire scalar
evaluation, even when lookups in the surrounding context already cost 1+q. -/
theorem metered_entry (a : Chip F X Y) (x : X) (w q : ℕ) :
    let y := a.code.metered (1+q) (x,w)
    y.1 = a.eval w x ∧ (1+q)+y.2 ≤ (1+q)*(1+a.charge w) := by
  obtain ⟨r,hr,bill⟩ := Scope.reads a.code (x,w)
  obtain ⟨value,time⟩ := a.realized x w
  dsimp only
  rw [bill q]
  refine ⟨value,?_⟩
  change (1+q)+((a.code.run (x,w)).2+r*q) ≤ _
  rw [Nat.mul_add,Nat.mul_one]
  apply Nat.add_le_add_left
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm q]
  exact Nat.add_le_add time (Nat.mul_le_mul_right q (hr.trans time))

end NR53.Chip
