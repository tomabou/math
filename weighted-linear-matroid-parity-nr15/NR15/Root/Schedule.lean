import NR15.Root.TrialOrder

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Net
open NR15.DP
variable {f g x y z w : I → F} {L M : List (Gate I F)}
  {P V R Q : Finset ℕ} {A : Columns F}
  {D : ℕ → I → F} {a b c d : Col F} {r : F} {i j k : ℕ}

variable {u v : Token I F} {X Y : List (Token I F)} {E B : Deck I F}
    {η : ℕ → Finset I}


abbrev Request := ℕ × ℕ
abbrev Plan := List Request

def actual (A : Columns F) (η : ℕ → Finset I) (r : Request) : Trial I F :=
  (A r.1,A r.2,η r.1)

def inquire (X : List (Token I F)) (p : ℕ → ℕ) := X.map (fun u => (u.2,p u.2))

structure Panel (K : Matrix I I F) (V : Finset ℕ) (A : Columns F)
    (D : ℕ → I → F) (η : ℕ → Finset I)
    (R U : Finset ℕ) (X : List (Token I F)) (p : ℕ → ℕ) : Prop extends Packet K V A D η U X where
  sub : U ⊆ R
  init : ∀ i ∈ U, ∀ j ∈ R, j ∉ U → i < j
  pointer : ∀ u ∈ X, Links D U (A (p u.2)) u.1.1.2
  stop : ∀ u ∈ X, Vanish (R \ U) (A u.2)
  rear : ∀ u ∈ X, Vanish (R \ U) (A (p u.2))

inductive Schedule (K : Matrix I I F) (V : Finset ℕ) (A : Columns F)
    (D : ℕ → I → F) (η : ℕ → Finset I) (R : Finset ℕ) :
    Finset ℕ → Plan → Stages I F → Prop where
  | endAt {U : Finset ℕ} : Schedule K V A D η R U [] []
  | next {U : Finset ℕ} {X : List (Token I F)} {p : ℕ → ℕ} {L : Plan} {M : Stages I F}
      (s : Panel K V A D η R U X p)
      (q : Schedule K V A D η R (U ∪ tags X) L M) :
      Schedule K V A D η R U (L ++ inquire X p) (X.map Prod.fst :: M)

variable {U₀ : Finset ℕ} {k₀ : ℕ → ℕ} {J : Plan} {C : Cards I (Gate I F)} {W : Stages I F}

theorem Protocol.append {L : List (Trial I F)} {T : Cards I (Gate I F)}
    (a : Protocol R V A D η L C) (b : Protocol R V A D η (J.map (actual A η)) T) :
    Protocol R V A D η (L++J.map (actual A η)) (C++T) := by
  induction a with
  | nil => exact b
  | head e t l x y r u v _ ih =>
    rw [List.append_assoc]
    exact .head e t l x y r u v ih

theorem Panel.protocol (s : Panel K V A D η R U₀ X k₀)
    (p : StackOK V A D η U₀ B) :
    Protocol R V A D η ((inquire X k₀).map (actual A η))
      (zip fold (B.map Prod.fst) (X.map Prod.fst)) := by
  suffices ∀ Y, Y ⊆ X → Protocol R V A D η ((inquire Y k₀).map (actual A η))
      (zip fold (B.map Prod.fst) (Y.map Prod.fst)) from this X (List.Subset.refl _)
  intro Y m
  induction Y with
  | nil => exact .nil
  | cons u Y ih =>
    have t := m (List.mem_cons_self : u ∈ _)
    exact .head p s.sub s.init (s.column _ t) (s.pointer _ t) (s.value _ t).symm
      (s.stop _ t) (s.rear _ t) (ih (fun _ q => m (.tail _ q)))

theorem Schedule.protocol (s : Schedule K V A D η R U₀ J W)
    (p : StackOK V A D η U₀ B) :
    Protocol R V A D η (J.map (actual A η)) (windows K W (B.map Prod.fst)) := by
  induction s generalizing B with
  | endAt => exact .nil
  | @next U X i L M s d ih =>
    have g := ih (p.advance s.toPacket)
    rw [unstamped] at g
    rw [List.map_append,windows]
    exact g.append (s.protocol p)

theorem Schedule.run (g : Triangle R V A) (s : Schedule K V A D η R {0,1} J W)
    (l : 0 ∉ V) (m : 1 ∉ V) (t : η 0 = ∅) (v : η 1 = ∅)
    {u : Option (Finset I)} (r : Run R V A η (J.map (actual A η)) u) :
    Answer (test (D 0) (D 1)) (tables K W) u :=
  (s.protocol (initial l m t v)).run g r

end Net
end NR15.Root.Flag
