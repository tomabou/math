import NR15.Run.Refill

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

inductive Network (r : Work S X) (K ρ : ℝ) (B : ℕ) (d : Mem S) : ℕ → List X → Prop
  | zero : Network r K ρ B d 0 []
  | step {n : ℕ} {xs ys : List X} {p : Motion S X} {ok : S → Prop} {v : S} :
      Network r K ρ B d n xs → Safe p r ok n B K ρ → ok (d n) →
      Tape p (d n) xs ys v → Network r K ρ B d (n+1) ys

def fresh (d : Mem S) (B : ℕ) (pad : Mem X) : Mem (Seat S X) :=
  fun i => (B,d i,0,pad)

variable {d : Mem S}

theorem Network.start (g : Network r K ρ B d n xs) (e : n = 0) : xs = [] := by
  subst n
  cases g
  rfl

theorem Network.transmit (g : Network r K ρ B d n xs) (e : xs.length ≤ m*B)
    (pad : Mem X) :
    ∃ l : List (Mem X), (n = 0 → l = []) ∧ (0 < n → l.length = m) ∧
      source B l pad xs ∧ Ready r K (reserve B ρ) (fresh d B pad) n l := by
  induction g with
  | zero => exact ⟨[],fun _ => rfl,by simp,source.empty B [] pad,ready_empty _ _ _ _⟩
  | @step n xs ys p ok v g f o u ih =>
    obtain ⟨l,z,w,a,b⟩ := ih (u.length.trans e)
    have t : Stock B l pad 0 n m xs := by
      refine ⟨Nat.zero_le _,fun h => ⟨rfl,z h⟩,fun h => (w (Nat.pos_of_ne_zero h)).ge,?_,a⟩
      by_cases h : n = 0
      · simp [g.start h]
      rw [w (Nat.pos_of_ne_zero h),zero_add]
      exact u.length.trans e
    obtain ⟨q,y,m,s⟩ := f.generate o u pad t e
    refine ⟨q,by simp,fun _ => y,m,b.pass ?_⟩
    simpa only [fresh,Nat.cast_zero,zero_mul] using s

def Tag (f : X → Bool) (arr : Mem X) := f (arr 0)

theorem tag_make {f : X → Bool}
    (h : f x = true) (w : l.length = m+1)
    (e : ∀ i < m, ∀ a, l[i]? = some a → f (a 0) = true)
    (t : l[m]? = some arr) (z : f (arr 0) = false) :
    Pipe.Closed (Tag f) (fun _ => x) l arr := by
  suffices ∀ a : Mem X, f (a 0) = true → Pipe.Closed (Tag f) a l arr from this _ h
  clear h
  induction m generalizing l with
  | zero =>
    obtain _|⟨a,_|⟨b,l⟩⟩ := l
    · simp at w
    · simp at t
      subst a
      exact fun a k => .next k (.stop z)
    simp at w
  | succ m ih =>
    cases l with
    | nil => simp at w
    | cons a l =>
      intro b h
      refine .next h ?_
      exact ih (Nat.succ.inj w) (fun i u => e (i+1) (Nat.succ_lt_succ u)) t a
        (e 0 (Nat.succ_pos _) a rfl)

end Flow

end NR15.Run
