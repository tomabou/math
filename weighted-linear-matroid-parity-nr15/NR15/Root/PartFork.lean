import NR15.Root.PartLoose

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Partition
open NR53 NR15.Run Finset NR15.Root.Flag NR15.Root.Flag.M1
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
    {S T U V B : Finset I} {v : Seed F} {f : I → F} {l t u : Stack} {L M : List (Section I F)}
    {i j k : I} {m n : ℕ} {A C : Inventory F} {q : Mem Bool} {D : Mem F}

variable {P : ℕ} {x w z : Cursor F} {b B₀ : Blocks} {d r : ℕ}
local notation "sz" => Fintype.card I

variable (s : Stored K h e χ v) (a : Stars K h) (g : Graded K χ Bool.not)
    (pr : Graded K p Neg.neg) (idx : n < b.1) (v₀ : Slice K h χ e T S (b.2 n))
    (q₀ : pending e T q) (prev : Listed K h e χ p (Fintype.card I / 2) univ L T A)

local notation "X" => atBlock v b n q A
local notation "chunk" => Prod.snd (Prod.snd b n)
local notation "darkIds" => picked v (source v)
local notation "fees" => credit χ S

theorem reached_closed {Q : Finset I} (r : Reached K h Q f S L T)
    (o : AllOrNone h S) : AllOrNone h T := by
  induction r with
  | stop => exact o
  | head p _ _ _ _ ih =>
    apply ih
    intro i m j n
    obtain ⟨r,t⟩ := mem_sdiff.mp m
    exact mem_sdiff.mpr ⟨o i r _ n,fun a => t (p.closed _ a _ n.symm)⟩

include s a g pr idx v₀ q₀ prev
set_option maxHeartbeats 600000 in
theorem via_fork (m : (b.2 n).1 = 1) (ch : Children P a e χ p v) :
    transfer P K h e χ p v b n A q T S := by
  obtain ⟨rk,y,fm⟩ : Path.RankOne K S (T \ S) ∧ 2*S.card ≤ T.card ∧ (dark χ S).Nonempty := by
    rcases v₀.taken with ⟨r,_⟩|⟨_,w,t,i,u,d⟩|⟨r,_⟩
    · omega
    · exact ⟨w,t,i,mem_filter.mpr ⟨u,d⟩⟩
    omega
  have h' : 2*S.card ≤ sz := y.trans (card_le_univ _)
  have c : (T \ S).Nonempty := by
    rw [← card_pos,card_sdiff_of_subset v₀.side]
    have e := card_pos.mpr v₀.ne
    omega
  let mask := remove chunk q
  have g₁ := pick_ok s (S:=univ) s.all
  have v₁ := mask_removed s v₀.listed q₀
  obtain ⟨i,o,w⟩ := survived s v₀.listed g₁ v₁ g c rk
  obtain ⟨run,L₁,U,left,c₁,c₂,t⟩ := m1_result s v₀.listed g pr a v₀.full i
  let r := m1 v chunk (e i)
  have u := card_le_card left.narrow
  have o₀ := reached_closed left v₀.full
  obtain ⟨z,B,M,d₁,d₂,d',b',l,w'⟩ := ch _ o₀ (by omega) r.2 c₂
  have piece := l.cast a o₀
  have u₁ : Fintype.card U / 2 ≤ sz / 2 := by rw [Fintype.card_coe]; omega
  have right := piece.order.grow u₁
  have pz := Flag.middle a v₀.side rk (by omega : S.card ≤ sz / 2) o left right
  have cost := w'.trans (grant_child v₀.ne h' left.narrow P)

  have q' := identify_charge s v₀.listed g₁ v₀.ne fm mask
  change survivor v chunk darkIds mask = e i at w
  rw [w] at q'
  have a₁ : r.1.1+1 ≤ fees := by
    rw [show r.1.1 = L₁.length from c₁.1]
    exact (Nat.add_le_add_right (M1.Reached.length left) 1).trans (credit_left v₀.ne)
  have b₁ : B.1+1 ≤ fees := by
    have d := piece.length
    have t := credit_left (χ:=χ) v₀.ne
    omega
  have l₁ := (stage_charge s v₀.listed g₁ v₀.ne).2
  have p₁ := credit_m1 (χ:=χ) v₀.ne
  have r₁ := fork_run (x:=X) (z:=z) (n:=fees+d₁)
    (y:=r) (m:=e i) (l₁.trans (Nat.le_add_right ..))
    (a₁.trans (Nat.le_add_right ..)) ((identify F).mono q' (Nat.le_add_right ..))
    ((m1op F).mono run (p₁.trans (Nat.le_add_right ..)))
    ((initial F).mono d' (Nat.le_add_left ..))
  let x₀ := next X mask (concat A r.1)
  have r₂ := pop_run x₀ b₁
  have y₁ := concatenate (concatenate prev.coded c₁) piece.coded
  rw [List.append_assoc] at y₁
  refine ⟨_,_,⟨prev.order.append pz,y₁,
      prev.tint.append (t.append piece.tint),
      prev.strict.append ((reached_strict a left).append piece.strict)⟩,?_⟩
  intro y k e₁
  have bb : (engine F).recurse X = true := decide_eq_true m
  exact (Nest.Work.node (forward idx q A v) bb r₁ b' r₂ e₁).inc
    (by unfold grant; omega)

end NR15.Root.Partition
