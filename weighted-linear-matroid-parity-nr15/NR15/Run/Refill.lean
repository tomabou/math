import NR15.Run.Cycle

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}


namespace Flow
variable {S : Type} {B i j a m : ℕ}
  {xs ys zs ws : List X} {buf arr : Mem X}
  {s u v : S} {z : X}


open Pipe
variable {p : Motion S X} {r : Work S X} {K A ρ : ℝ}
  {l L w : List (Mem X)} {seat : Seat S X} {δ : ℝ}

variable {ok : S → Prop} {pad : Mem X}

def Stock (B : ℕ) (l : List (Mem X)) (buf : Mem X) (i n m : ℕ) (xs : List X) : Prop :=
  i ≤ 2*B ∧ (n = 0 → i = 0 ∧ l = []) ∧ (n ≠ 0 → m ≤ l.length) ∧
    xs.length ≤ i + l.length*B ∧ Match B l buf i xs

theorem Match.pack (h : Match B (arr::l) buf n xs) (b : 0 < B)
    (a : xs.length ≤ n+(arr::l).length*B) :
    Match B l (tab (buf 0) (n+B) (extend buf n arr)) (n+B) xs := by
  have f := h.attach b a
  intro i hi
  rw [← f _ hi]
  unfold Stream
  by_cases q : i < n+B
  · rw [ite_eq_left q,ite_eq_left q,tab_in _ _ q]
  have e : (i-(n+B))/B < l.length := by
    rw [Nat.div_lt_iff_lt_mul b]
    rw [List.length_cons,add_mul,one_mul] at a
    omega
  simp only [ite_eq_right q,List.getElem?_eq_getElem e,Option.getD_some]

theorem Safe.spend (f : Safe p r ok n B K ρ) (h : i ≤ 2*B) (e : (B:ℝ) ≤ t) :
    1 ≤ t ∧ (i : ℝ) ≤ 2*t := by
  have b : (1:ℝ) ≤ B := by exact_mod_cast f.pos
  exact ⟨b.trans e,(show (i:ℝ) ≤ 2*B by exact_mod_cast h).trans (by linarith)⟩

def Generates (r : Work S X) (K ρ : ℝ) (n B : ℕ) (s : S) (l : List (Mem X))
    (buf : Mem X) (i m : ℕ) (pad : Mem X) (ys : List X) :=
  ∃ w : List (Mem X), w.length = m ∧ source B w pad ys ∧
    Ledger r K (reserve B ρ) n (B,s,i,buf) (i*ρ) l w

theorem Safe.generate (f : Safe p r ok n B K ρ) (o : ok s)
    (g : Tape p s xs ys v) (pad : Mem X)
    (stock : Stock B l buf i n m xs) (slots : ys.length ≤ m*B) :
    Generates r K ρ n B s l buf i m pad ys := by
  induction m generalizing s xs ys v l buf i with
  | zero =>
    have h : ys = [] := List.length_eq_zero_iff.mp (by simpa using slots)
    subst ys
    exact ⟨[],rfl,source.empty B [] pad,.empty (f.available stock.1)⟩
  | succ m ih =>
    have len : (ys.drop B).length ≤ m*B := by
      rw [List.length_drop]
      rw [Nat.succ_mul] at slots;omega
    obtain ⟨h,e,y,a,t⟩ := stock
    have d := f.available h
    by_cases z : want ((B,s,i,buf),n) = true
    · have z₀ : 0 < n ∧ i < B := by simpa [want] using z
      have v₀ := y z₀.1.ne'
      cases l with
      | nil => simp at v₀
      | cons arr l =>
        let x := tab (buf 0) (i+B) (extend buf i arr)
        have u : xs.length ≤ i+B+l.length*B := by
          rw [List.length_cons,add_mul,one_mul] at a;omega
        obtain ⟨s',c,out,t',v',j,good,_,ci,b,cost,seen,next,w,p⟩ :=
          f.process o g (buf:=x) (t.pack f.pos a) u (.inl (by omega))
        have st : Stock B l (tail x (i+B) c) (i+B-c) n m (xs.drop c) :=
          ⟨by omega,fun q => False.elim (z₀.1.ne' q),fun _ => Nat.succ_le_succ_iff.mp v₀,p,w⟩
        obtain ⟨q,sq,read,account⟩ := ih good next st len
        refine ⟨out::q,by simp [sq],source.join seen read f.pos,?_⟩
        have b' := f.spend (show i+B ≤ 2*B by omega) b
        apply Ledger.take account b'.1 z d
        · simp only [move,join,z,↓reduceIte]
          exact ⟨b'.2,b'.1,s',c,j,rfl⟩
        rw [Nat.cast_sub ci,Nat.cast_add]
        linarith only [cost]
    · have z₀ : B ≤ i ∨ n = 0 ∧ i = 0 ∧ l = [] := by
        by_cases a : n = 0
        · exact .inr ⟨a,e a⟩
        exact .inl (le_of_not_gt fun v => z (by simp [want,Nat.pos_of_ne_zero a,v]))
      obtain ⟨s',c,out,t',v',j,good,_,ci,b,cost,seen,next,w,p⟩ := f.process o g t a z₀
      have st : Stock B l (tail buf i c) (i-c) n m (xs.drop c) :=
        ⟨by omega,fun q => ⟨by rw [(e q).1];simp,(e q).2⟩,fun q => (Nat.le_succ m).trans (y q),p,w⟩
      obtain ⟨q,sq,read,account⟩ := ih good next st len
      refine ⟨out::q,by simp [sq],source.join seen read f.pos,?_⟩
      have b' := f.spend h b
      apply Ledger.hold account b'.1 (Bool.eq_false_iff.mpr z) d
      · intro m
        simp only [move,join,ite_eq_right z]
        exact ⟨b'.2,b'.1,s',c,j,rfl⟩
      rw [Nat.cast_sub ci,reserve]
      linarith only [cost,mul_nonneg (Nat.cast_nonneg (α:=ℝ) B) f.fee]

end Flow

end NR15.Run
