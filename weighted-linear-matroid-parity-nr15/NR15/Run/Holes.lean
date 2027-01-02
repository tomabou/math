import NR15.Run.Align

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

variable {q : Tick S X Y} {pr : Print S X Y} {ds : List Y}

variable {f : X → Bool} {need : S → Bool} {blank : X} {nilY : Y}

abbrev Act (S X : Type) := S → Option X → X → S → ℕ → Prop

def keep (f : X → Bool) (x : X) (xs : List X) :=
  if f x then x::xs else xs

inductive Play (p : Act S X) (f : X → Bool) :
    S → List X → List X → S → ℕ → Prop
  | done (s : S) : Play p f s [] [] s 0
  | spin {s u v : S} {xs ys : List X} {y : X} {j k : ℕ} :
      p s none y u j → Play p f u xs ys v k →
      Play p f s xs (keep f y ys) v (j+1+k)
  | next {s u v : S} {xs ys : List X} {x y : X} {j k : ℕ} :
      p s (some x) y u j → Play p f u xs ys v k →
      Play p f s (x::xs) (keep f y ys) v (j+k)

inductive Delayed (p : Act S X) (f : X → Bool) (blank : X) :
    Motion (S × ℕ) X
  | wait (s : S) (i : ℕ) : Delayed p f blank (s,i+1) none blank (s,i)
  | hole {s u : S} {z x y : X} {d : ℕ} :
      p s (some x) y u d → f z = false → Delayed p f blank (s,0) (some z) blank (s,0)
  | exec {s u : S} {r : Option X} {y : X} {d : ℕ} :
      p s r y u d → (∀ x, r = some x → f x = true) → Delayed p f blank (s,0) r y (u,d)

variable {p₀ : Act S X}

theorem keep_append (f : X → Bool) (y : X) (ys ws : List X) :
    keep f y ys ++ ws = keep f y (ys ++ ws) := by
  unfold keep;split <;> rfl

theorem Play.append (h : Play p₀ f s xs ys v j) (k : Play p₀ f v zs ws u i) :
    Play p₀ f s (xs ++ zs) (ys ++ ws) u (j+i) := by
  induction h with
  | done => simpa using k
  | spin a _ ih =>
    rw [add_assoc,keep_append]
    exact .spin a (ih k)
  | next a _ ih =>
    rw [add_assoc,List.cons_append,keep_append]
    exact .next a (ih k)

theorem wait_all (b : ℕ) (s : S) :
    Tape (Delayed p₀ f blank) (s,b) [] (List.replicate b blank) (s,0) := by
  induction b with
  | zero => exact .done _
  | succ b ih =>
    rw [List.replicate_succ]
    exact .spin (.wait _ _) ih

theorem Play.expand (h : Play p₀ f s xs ys v j) (b : f blank = false)
    (l : List X) (e : l.filter f = xs) :
    ∃ i ≤ l.length, ∃ z,
      Tape (Delayed p₀ f blank) (s,0) (l.take i) z (v,0) ∧
      z.filter f = ys ∧ z.length = i+j := by
  induction h generalizing l with
  | done => exact ⟨0,Nat.zero_le _,[],.done _,rfl,rfl⟩
  | @spin s u v xs ys y a j z _ ih =>
    obtain ⟨i,k,r,t,h₀,w⟩ := ih l e
    refine ⟨_,k,y::(List.replicate a blank ++ r),
      .spin (.exec z (by simp)) ((wait_all a u).append t),?_,?_⟩
    · simp [List.filter_cons,keep,b,h₀,List.filter_replicate]
    simp;omega
  | @next s u v xs ys x y a j z _ ih =>
    induction l with
    | nil => simp at e
    | cons d l i₀ =>
      cases h₀ : f d
      · obtain ⟨i,k,r,t,h₁,w⟩ := i₀ (by simpa [List.filter_cons,h₀] using e)
        refine ⟨i+1,Nat.succ_le_succ k,blank::r,.next (.hole z h₀) t,?_,?_⟩
        · simp [List.filter_cons,b,h₁]
        simp;omega
      simp only [List.filter_cons,h₀,↓reduceIte,List.cons.injEq] at e
      obtain ⟨rfl,r₀⟩ := e
      obtain ⟨i,k,r,t,h₁,w⟩ := ih l r₀
      refine ⟨i+1,Nat.succ_le_succ k,y::(List.replicate a blank ++ r),
        .next (.exec z (fun x g => (Option.some.inj g) ▸ h₀)) ((wait_all a u).append t),?_,?_⟩
      · simp [List.filter_cons,keep,b,h₁,List.filter_replicate]
      simp;omega

end Flow

end NR15.Run
