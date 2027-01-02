import NR15.Flag.Tail

/-! Numerical projection of a tail execution. A periodic release consumes
h accumulated visits. Two extra releases (entry into the unbuffered
part and the final release), and one per special motion, are allowed. -/
set_option autoImplicit false
namespace NR15.Flag.Tail
open Finset NR53 Snapshot
variable {F : Type} [Field F] {r p e : ℕ} {A : Mat F r p} {c : Fin p → ℤ}
  {U V W : Snapshot r p e} {B C D : Counts} {X Y Z K : Selection p}
  {f Q a l k g a' l' k' h q b m t E : ℕ}

theorem append_counts (B C D : Counts) :
    B.append (C.append D) = (B.append C).append D := by
  simp only [Counts.append,add_assoc]

theorem History.join (u : History A c f Q U X V Y B a l k)
    (v : History A c f Q V Y W Z C a' l' k') :
    History A c f Q U X W Z (B.append C) (a+a') (l+l') (k+k') := by
  induction v with
  | start _ => exact u
  | silent _ step same ih =>
    rw [append_counts]
    exact .silent ih step same
  | watch _ J E agree guard ih =>
    rw [append_counts,← add_assoc k]
    exact .watch ih J E agree guard
  | release _ J old new ih =>
    rw [← add_assoc k]
    exact .release ih J old new

/-- The segment history is allowed to contain arbitrary numerical
actions, and a preparation and a consumption can be in the same segment.
The last four indices count visits, releases, real flips and the
height sum. The next-to-last field before these is the release credit. -/
inductive Execution (A : Mat F r p) (c : Fin p → ℤ) (f Q h q b : ℕ)
    (U : Snapshot r p e) (X : Selection p) :
    Snapshot r p e → Selection p → Counts → ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | start (ok : U.valid A c) :
      Execution A c f Q h q b U X U X Counts.zero (h*2) 0 0 0 0
  | pass {V W Y Z B C t a l k g a' k' g' δ}
      (pre : Execution A c f Q h q b U X V Y B t a l k g)
      (part : History A c f Q V Y W Z C a' 0 k')
      (pair : a' ≤ 2) (active : 0 < V.live.card) (tree : pending V ≤ 3*V.live.card)
      (area : V.live.card*δ ≤ C.area)
      (move : Progress h q b V.live.card (pending V) (pending W) δ g') :
      Execution A c f Q h q b U X W Z (B.append C) (t+a') (a+a') l (k+k') (g+g')
  | quiet {V W Y Z B C t a l k g a' k' : _}
      (pre : Execution A c f Q h q b U X V Y B t a l k g)
      (part : History A c f Q V Y W Z C a' 0 k')
      (same : pending W ≤ pending V) (rare : a' ≤ C.special) :
      Execution A c f Q h q b U X W Z (B.append C) (t+h*C.special) (a+a') l (k+k') g
  | release {V Y B t a l k g : _}
      (pre : Execution A c f Q h q b U X V Y B t a l k g) (Z : Selection p)
      (credit : h ≤ t) (old : Y.card ≤ Q) (new : Z.card ≤ Q) :
      Execution A c f Q h q b U X V Z B (t-h) a (l+1) (k+distance Y Z) g

structure Ledger (A : Mat F r p) (c : Fin p → ℤ) (f Q h q b : ℕ)
    (U : Snapshot r p e) (X : Selection p) (V : Snapshot r p e) (Y : Selection p)
    (B : Counts) (t a l k g : ℕ) : Prop where
  history : History A c f Q U X V Y B a l k
  debit : Debit A c h q b U V B g
  visits : a ≤ 2*g+B.special
  credit : t + h*l ≤ a+h*(B.special+2)

theorem Execution.ledger (u : Execution A c f Q h q b U X V Y B t a l k g) :
    Ledger A c f Q h q b U X V Y B t a l k g := by
  induction u with
  | start ok =>
    exact ⟨.start ok,.empty ok,le_rfl,by simp [Counts.zero]⟩
  | @pass V W Y Z B C t a l k g a' k' g' δ pre part pair active tree area move ih =>
    obtain ⟨v,d,n,w⟩ := ih
    refine ⟨v.join part,d.join (.step part.prefix active tree area move),?_,?_⟩
    · have := move.positive
      simp only [Counts.append]
      omega
    · simp only [Counts.append,mul_add] at w ⊢
      omega
  | @quiet V W Y Z B C t a l k g a' k' pre part same rare ih =>
    obtain ⟨v,d,n,w⟩ := ih
    refine ⟨v.join part,d.join (.silent part.prefix same),?_,?_⟩
    · simp only [Counts.append]
      omega
    · simp only [Counts.append,mul_add] at w ⊢
      omega
  | @release V Y B t a l k g pre Z credit old new ih =>
    obtain ⟨v,d,n,w⟩ := ih
    refine ⟨.release v Z old new,d,n,?_⟩
    rw [Nat.mul_succ]
    omega

theorem Execution.t0 (u : Execution A c f Q h q b V V.chosen W Y C t a l k g)
    (hf : 0 < f) (hh : 0 < h) (hr : r ≤ h*h) (limit : q*b ≤ h*E)
    (full : Completed A K ∅) (start : 4*cost c K ≤ U.amount c + 12*r)
    (empty : U.marks = ∅) (small : U.vertices ≤ 2*r)
    (prior : Prefix A c U V B) (size : pending V ≤ 3*V.live.card)
    (space : Q ≤ f*h*h) (leaves : m ≤ h*a+k) :
    volume h g k m l (B.append C).special ≤
      500000*(f+1)*h*h*scale r h V.live.card E := by
  obtain ⟨y,d,n,w⟩ := u.ledger
  apply Tail.t0 hf hh hr limit full start empty small prior d y size _ _ space leaves
  · simp only [Counts.append]
    omega
  · simp only [Counts.append,mul_add] at w ⊢
    omega

end NR15.Flag.Tail
