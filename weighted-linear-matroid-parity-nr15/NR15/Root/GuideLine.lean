import NR15.Root.Guide

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Roll
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Booth NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {v : ℕ → I → F} {f g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {G : Finset I} {e : I → ℕ}
    {X D V R : Finset ℕ} {S T Q U : Finset I}
    {J J₁ J₂ : Net.Plan} {B : Block I F} {W : Stages I F} {Y : Sequence I F}

variable {w : Rack I F}

open DNS DNS.Spine
open NR15.Root.Index (Schema device)
variable {v₁ : Seed F} {f₁ : Mem F} {pre : Leads F} {C : Wires.Code F}
    {Δ : Mem F × Grid F} {j₀ k₀ : I}

variable (store₀ : Stored K owner e χ v₁) (token : ∀ i, f₁ (e i) = f i)
  (rd : Reading pre a b w.wire w.pegs w.vec e χ)
  (s : Framed w) (s₁ : Stars K owner) (p₀ : Painted w K f χ price b)

variable {z₀ : Strip} {y : Vista} (st : StripAt w z₀) (vs : VistaAt w K f y)
    (g₀ : Gauged w K f Δ)

variable {lo hi : ℕ}

variable {r₁ d₁ : ℕ}
local notation "grid₀" => picture z₀ lo hi r₁ d₁
local notation "lz" => len z₀
local notation "slice₀" => min (lo+1) (len z₀)
local notation "packed" => chosen z₀ (len z₀)

variable (guide : Guide w z₀ lo hi r₁ d₁)
include st guide

theorem Guide.unity (m : j ∈ w.via) (q : rank grid₀ j < r₁) (h : i ∈ w.pegs) :
    w.baseRow K f i (sentry grid₀ (rank grid₀ j)) = w.baseRow K f i j := by
  rw [(guide.back st m q).2]
  obtain ⟨v,d⟩ := guide.lower _ m
  have y := (guide.same _ m).1
  by_cases b : anchor z₀ j < w.first i
  · rw [Rack.row (g:=0) y b,Rack.transit y,v,Rack.row (g:=0) m (d _ h b),Rack.transit m]
  have p := (mem_Ico.mp y).1
  have t := (mem_Ico.mp m).1
  have a : ¬j < w.first i := fun u => b ((guide.range j m).1.trans_lt u)
  simp [Rack.baseRow,show j ≠ 0 by omega,show anchor z₀ j ≠ 0 by omega,b,a]

theorem Guide.stop (m : i < r₁) :
    (intervals grid₀ i).1 + (intervals grid₀ i).2 ≤ w.width := by
  change (tab (0,0) r₁ (spanPair z₀ packed) i).1 + (tab (0,0) r₁ (spanPair z₀ packed) i).2 ≤ _
  rw [tab_in _ _ m]
  unfold spanPair
  split
  · rename_i t
    have p := guide.represent st ((signs_ok _ _).get t)
    have a := (guide.range _ p.1).2.1
    rw [p.2.1] at a
    exact (Nat.add_sub_of_le a.le).le.trans p.2.2
  exact Nat.zero_le _

theorem Guide.reach (m : j ∈ w.via) (q : rank grid₀ j < r₁) :
    (intervals grid₀ (rank grid₀ j)).1 ≤ j ∧
      j < (intervals grid₀ (rank grid₀ j)).1 + (intervals grid₀ (rank grid₀ j)).2 := by
  let k := rank grid₀ j
  obtain ⟨p,e⟩ := guide.back st m q
  change (packed).2 k = anchor z₀ j at e
  change (tab (0,0) r₁ (spanPair z₀ packed) k).1 ≤ j ∧
    j < (tab (0,0) r₁ (spanPair z₀ packed) k).1 + (tab (0,0) r₁ (spanPair z₀ packed) k).2
  rw [tab_in _ _ q,spanPair,ite_eq_left p,e]
  obtain ⟨a,b,_⟩ := guide.range _ m
  exact ⟨a,by dsimp only; omega⟩

theorem Guide.sent (m : j ∈ w.via) (q : rank grid₀ j < r₁) :
    sentry grid₀ (rank grid₀ j) ≠ 0 := by
  rw [(guide.back st m q).2]
  have := (mem_Ico.mp (guide.same _ m).1).1
  omega

include s
theorem Guide.close_iff (m : i ∈ w.pegs) :
    close grid₀ i = true ↔ w.width ≤ i ∧ lo ≤ w.first i ∧ w.first i < hi := by
  change tab false (2*lz) _ i = true ↔ _
  rw [tab_in _ _ (show i < 2*lz by rw [st.len]; exact (s.bounded _ m).2)]
  simp [shading,st.len,st.low _ m,and_assoc]

theorem Guide.vista : VistaAt w K f grid₀ := by
  have eq₀ : (large grid₀).1 = w.width := st.len
  have eq₁ : (small grid₀).1 = slice₀ := rfl
  refine ⟨eq₀,?_,guide.thin,fun _ => guide.narrow st,?_,?_,?_,?_,?_,?_⟩
  · rw [eq₁,st.len]
    have := s.min
    exact ⟨by omega,min_le_right ..⟩
  · intro i m
    have a := (s.starts _ m).2.1
    unfold localSize
    split
    · rename_i z
      obtain ⟨u,v,g⟩ := (guide.close_iff s st m).mp z
      rw [eq₁,st.len]
      exact le_min ((guide.clipped _ m u v g).le.trans (Nat.le_succ _)) a
    rwa [eq₀]
  · intro i m
    exact Bool.eq_false_iff.mpr fun u => (mem_Ico.mp m).2.not_ge
      ((guide.close_iff s st (s.inside m)).mp u).1
  · intro j m
    change rank grid₀ j < r₁ ↔ _
    rw [guide.shade st m,color,st.ptr _ m,st.wire]
  · exact fun _ j z _ i => guide.unity st j z i
  · exact fun _ => guide.stop st
  exact fun _ j => guide.reach st j

end NR15.Root.Roll
