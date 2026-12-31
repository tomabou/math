import NR53.RackCode

/-! Two ordinary consecutive slots per representative, one for each side of the matrix. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Strand
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}
variable {H : ℕ} {a : Strip F} {b : Fin n → Fin n} {l₁ : Union.Links}
open Skew.Hubs.Strand
variable {Y : Type} {r : I → X} {A : I → Strip F} {D : I → Ids}
  {K : I → ℕ} {V : I → Links} {L : I → Union.Links} {U : I → ℝ}
  {B : I → Mem ℕ} {C : I → Mem ℕ} {Z : I → Display F}
open Front.Look Scope Reserve.Panel
variable {G : I → Front.Data F} {P : I → Tablet F} {W : I → ℕ}
  {Q : I → Front.Card F} {J : I → ℕ} {Ω : I → Scope.Plate F}
open NR53.OrderTree.Log.Renew
variable {p : Cue.Pool} {q : I → Cue.Pool} {S : I → Surface F} {m₀ n₀ : I → ℕ}
variable {M : I → Splice.Manual F} {V₀ : I → Mem Recall.Label} {A₀ : I → Reserve.Header}
  {W₀ : I → Bool}
variable {file : Reserve.Shelf} {loc : Mem ℕ} {u v t₁ K₀ K₁ : ℕ} {Q₀ : Reserve.Index}
open Reserve.Bundle Classical
variable {T₀ : I → Register} {R₀ : I → ℕ → ℕ} {p₀ : Register} {p₁ : Mem ℕ} {k₀ : ℕ}
variable {b₄ : Filing} {T₄ : I → Filing} {S₄ : I → Reserve.Index} {R₄ : I → Mem (Pile F)}
  {z₄ : Reserve.Index} {q₄ w₄ : Mem ℕ}
variable {r₅ : I → Mem ℕ} {m₅ : I → Filing}

def sideSlot (k : ℕ) (b : Bool) := 2*k + leg b

theorem slot_iff (i j : ℕ) (b c : Bool) :
    sideSlot i b = sideSlot j c ↔ i = j ∧ b = c := by
  cases b <;> cases c <;> simp [sideSlot,leg] <;> omega

def sideKey (r : ℕ) (b : Mem ℕ) (i : ℕ) :=
  sideSlot (b i) (decide (i < r))

def reindexSides (r : ℕ) (b : Mem ℕ) (a : Filing) (d : Ids) :=
  refile a (sideKey r b) d

theorem fixed_sideSlot {k : X → ℕ} {b : X → Bool} (q : Fixed F k) (u : Fixed F b) :
    Fixed F (fun x => sideSlot (k x) (b x)) :=
  ((Fixed.num 2).times q).inc (u.branch (.num 1) (.num 0))

theorem fixed_sideKey {k : X → ℕ} {b : X → Mem ℕ} {i : X → ℕ}
    (q : Fixed F k) (u : Fixed F b) (l : Fixed F i) :
    Fixed F (fun x => sideKey (k x) (b x) (i x)) :=
  fixed_sideSlot (u.get l) (l.lt q)

theorem paid_reindexSides (a : Paid F r T₄ T) (d : Paid F r D T) (k : Paid F r K T)
    (l : Paid F r B T) (h : Budget T) (t : ∀ i, ((D i).1:ℝ) ≤ T i) :
    Paid F r (fun i => reindexSides (K i) (B i) (T₄ i) (D i)) T := by
  apply (a.pair (d.pair (k.pair l))).seq
  apply paid_refile (R₀:=fun i => sideKey (K i) (B i)) (D:=D) (U:=fun _ => 1)
    Paid.input.fst Paid.input.snd.fst h (fun _ => le_rfl) (fun i => by rw [mul_one];exact t i)
  exact (fixed_sideKey Fixed.left.snd.snd.fst Fixed.left.snd.snd.snd
    Fixed.right).paid _ (fun _ => le_rfl)

/-! Constant-cost choice between all nonrepresentatives, a singleton and the empty shelf. -/
def portion (a : Bin) (i : ℕ) (narrow broad : Bool) :=
  if narrow then (dropItem a i).1 else
    if broad && a.1.2 i then enter Reserve.blank i else Reserve.blank

theorem portion_ok {a : Bin} (e : seated a) (i : ℕ) (u v : Bool) :
    Reserve.Exact (portion a i u v) ∧
    ∀ j, hit (portion a i u v) j ↔ hit a.1 j ∧
      (if u then j ≠ i else v = true ∧ j = i) := by
  cases u
  · simp only [portion,Bool.false_eq_true,↓reduceIte]
    split
    next h =>
      rw [Bool.and_eq_true] at h
      have z := (e.2 i).mp h.2
      refine ⟨blank_exact.enter _,fun j => ?_⟩
      rw [blank_exact.enter_hit]
      have q : ¬ hit Reserve.blank j := by simp [Reserve.blank,hit]
      grind
    next h =>
      rw [Bool.and_eq_true,e.2] at h
      refine ⟨blank_exact,fun j => ?_⟩
      have q : ¬ hit Reserve.blank j := by simp [Reserve.blank,hit]
      grind
  simpa only [portion,↓reduceIte] using! And.intro (e.drop_ok i).1.exact (e.drop_ok i).2

theorem fixed_portion {a : X → Bin} {i : X → ℕ} {u v : X → Bool}
    (p : Fixed F a) (k : Fixed F i) (x : Fixed F u) (y : Fixed F v) :
    Fixed F (fun j => portion (a j) (i j) (u j) (v j)) :=
  x.branch (fixed_dropItem p k).fst ((y.both (p.fst.snd.get k)).branch
    (fixed_enter fixed_blank k) fixed_blank)

end NR53.Reserve.Strand
