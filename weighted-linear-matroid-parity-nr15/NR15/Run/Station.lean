import NR15.Run.PayClock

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

def load (fee : Y → ℝ) (ds : List Y) := (ds.map fee).sum

structure Rates (S Y : Type) where
  price : Y → ℝ
  good : Y → Prop
  credit : S → ℝ
  localFee : ℝ
  fixedFee : ℝ

structure Accept (q : Tick S X Y) (ok : S → Prop) (p : Rates S Y) (n : ℕ) (ρ : ℝ)
    (s : S) (input : X) (u : S) (read : Bool) (y : Y) (t : ℝ) : Prop where
  one : 1 ≤ t
  code : q (s,input) (u,read,y) t
  within : ok u
  legal : p.good y
  top : n = 0 → read = false
  cost : t + p.price y + p.credit u ≤
    p.credit s + p.localFee + (1 - (pull read:ℝ))*ρ

/-- The semantic step imposes conditions only on the committed prefix.
A speculative suffix may be arbitrary, with the same credit inequality. -/
structure Station (p : Motion S X) (q : Tick S X Y) (pr : Print S X Y) (ok : S → Prop)
    (n B : ℕ) (K ρ : ℝ) (a : Rates S Y) (label : Y → X) : Prop where
  pos : 0 < B
  base : (B:ℝ) ≤ K
  fee : 0 ≤ ρ
  low : 1 ≤ a.fixedFee
  cells : ∀ y, a.good y → 0 ≤ a.price y
  enough : ∀ s, ok s → 0 ≤ a.credit s ∧ a.credit s + B*a.localFee + a.fixedFee ≤ K
  future : ∀ s, ok s → ∀ x, ∃ u r y t, Accept q ok a n ρ s x u r y t
  normal : ∀ {s u read x}, ok s → p s read x u → ∀ z : X, (∀ y, read = some y → z = y) →
    ∃ y t, Accept q ok a n ρ s z u read.isSome y t ∧ label y = x
  print : ∀ s, ok s → ∀ l, (∀ y ∈ l, a.good y) → List.length l = B →
    ∀ t, a.fixedFee + load a.price l ≤ t →
    ∃ out, Shows out (l.map label) ∧ ∀ d, Shows d l → pr ((B,s),d) out t

variable {a₀ : Rates S Y} {label : Y → X}

inductive Path (q : Tick S X Y) (ok : S → Prop) (p : Rates S Y) (n : ℕ) (ρ : ℝ) :
    S → Mem X → S → ℕ → List Y → ℝ → Prop
  | nil {s : S} {buf : Mem X} : ok s → Path q ok p n ρ s buf s 0 [] 0
  | cons {s u v : S} {buf : Mem X} {c : ℕ} {read : Bool} {y : Y}
      {l : List Y} {t b : ℝ} : Accept q ok p n ρ s (buf 0) u read y t →
      Path q ok p n ρ u (later buf read) v c l b →
      Path q ok p n ρ s buf v (pull read+c) (y::l) (t+b)

theorem Path.sound (h : Path q ok a₀ n ρ s buf v i ds t) :
    Tempo q s buf v i ds t ∧ ok v ∧ (∀ y ∈ ds, a₀.good y) ∧ (n = 0 → i = 0) ∧
    t + load a₀.price ds + a₀.credit v ≤ a₀.credit s +
      ds.length*a₀.localFee + (ds.length - (i:ℝ))*ρ := by
  induction h with
  | nil o => exact ⟨.nil ..,o,by simp,fun _ => rfl,by simp [load]⟩
  | @cons s u v buf c r y l t b w _ ih =>
    obtain ⟨k,h,g,f,m⟩ := ih
    refine ⟨.cons w.code w.one k,h,List.forall_mem_cons.mpr ⟨w.legal,g⟩,?_,?_⟩
    · intro e; simp [w.top e,pull,f e]
    simp only [load,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    linarith only [w.cost,m]

theorem Station.more (h : Station p q pr ok n B K ρ a₀ label)
    (o : ok s) (buf : Mem X) (m : ℕ) :
    ∃ u i l t, Path q ok a₀ n ρ s buf u i l t ∧ l.length = m := by
  induction m generalizing s buf with
  | zero => exact ⟨_,_,_,_,.nil o,rfl⟩
  | succ m ih =>
    obtain ⟨u,r,y,t,z⟩ := h.future s o (buf 0)
    obtain ⟨v,i,l,b,k,f⟩ := ih z.within (later buf r)
    exact ⟨_,_,_,_,.cons z k,by simp [f]⟩

end Flow

end NR15.Run
