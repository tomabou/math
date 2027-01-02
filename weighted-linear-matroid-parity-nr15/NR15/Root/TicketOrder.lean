import NR15.Root.NetTrail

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

abbrev Token (I F : Type) := Item I (Gate I F) × ℕ
abbrev Stub (I F : Type) := Item I (PathList I F) × Finset ℕ
abbrev Deck (I F : Type) := List (Stub I F)
variable {u v : Token I F} {X Y : List (Token I F)} {E B : Deck I F}

def stamp (K : Matrix I I F) (u : Token I F) (b : Stub I F) : Stub I F :=
  (join (·++·) (rename (transit K) u.1) b.1,insert u.2 b.2)

def batch (K : Matrix I I F) (B : Deck I F) (X : List (Token I F)) : Deck I F :=
  (X.flatMap fun u => B.map (stamp K u)) ++ B

theorem batch_nil (K : Matrix I I F) (B : Deck I F) : batch K B [] = B := rfl

theorem batch_cons (K : Matrix I I F) (B : Deck I F) (u : Token I F)
    (X : List (Token I F)) :
    batch K B (u::X) = B.map (stamp K u) ++ batch K B X := by simp [batch]

theorem unstamped (K : Matrix I I F) (B : Deck I F) (X : List (Token I F)) :
    (batch K B X).map Prod.fst =
      zip (·++·) (B.map Prod.fst) (options K (X.map Prod.fst)) := by
  induction X with
  | nil =>
    rw [batch_nil]
    simp [zip,options,List.map_map,Function.comp_def,join,skip]
  | cons u X ih =>
    rw [batch_cons,List.map_append,ih]
    simp [zip,options,List.map_map,Function.comp_def,stamp]

def descending (B : Deck I F) := B.Pairwise fun u v => ¬Covers v.2 u.2
def sorted (X : List (Token I F)) := X.Pairwise fun u v => u.2 > v.2
def after (B : Deck I F) (X : List (Token I F)) :=
  ∀ u ∈ X, ∀ b ∈ B, ∀ k ∈ b.2, k < u.2

theorem covers_drop (p : Covers (insert i P) (insert i Q)) (t : i ∉ Q) :
    Covers P Q := by
  intro j m n
  have b : j ≠ i := by rintro rfl; contradiction
  obtain ⟨k,v,w,z⟩ := p j (mem_insert_of_mem m) (by simp [b,n])
  have d : k ≠ i := by rintro rfl; exact w (mem_insert_self ..)
  exact ⟨k,(mem_insert.mp v).resolve_left d,fun h => w (mem_insert_of_mem h),z⟩

theorem same (p : descending B) (a : ∀ b ∈ B, u.2 ∉ b.2) :
    descending (B.map (stamp K u)) := by
  rw [descending,List.pairwise_map]
  induction B with
  | nil => simp
  | cons b B ih =>
    obtain ⟨g,t⟩ := List.pairwise_cons.mp p
    exact List.pairwise_cons.mpr ⟨fun c m q => g _ m
      (covers_drop q (a _ List.mem_cons_self)),ih t (fun _ m => a _ (.tail _ m))⟩

theorem mem_batch {b : Stub I F} :
    b ∈ batch K B X ↔ b ∈ B ∨ ∃ u ∈ X, ∃ c ∈ B, stamp K u c = b := by
  simp [batch,or_comm]

theorem descent (p : descending B) (c : sorted X) (t : after B X) :
    descending (batch K B X) := by
  induction X with
  | nil => exact p
  | cons u X ih =>
    obtain ⟨v,y⟩ := List.pairwise_cons.mp c
    have k (b) (m : b ∈ B) (j) (q : j ∈ b.2) := t u List.mem_cons_self b m j q
    have n (b) (m : b ∈ B) : u.2 ∉ b.2 := fun h => (k b m _ h).false
    rw [batch_cons,descending,List.pairwise_append]
    refine ⟨same p n,ih y (fun _ a => t _ (.tail _ a)),?_⟩
    intro b r d e h
    obtain ⟨b,r,rfl⟩ := List.mem_map.mp r
    have l (j) (m : j ∈ d.2) : j < u.2 := by
      rcases mem_batch.mp e with q|⟨l,q,c,a,rfl⟩
      · exact k _ q _ m
      exact (mem_insert.mp m).elim (fun e => e ▸ v _ q) (k _ a _)
    obtain ⟨j,m,_,z⟩ := h _ (mem_insert_self ..) (fun m => (l _ m).false)
    exact z.not_ge (l _ m).le

end Net
end NR15.Root.Flag
