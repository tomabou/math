import NR15.Root.Pointers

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

local notation "base₀" => (Rack.sheet w K f)
local notation "all₀" => Loom.atlas (Rack.sheet w K f) (Rack.D w K f)
local notation "ink₀" => painted z₀ (Loom.atlas (Rack.sheet w K f) (Rack.D w K f))

variable (foot : Foot w)
local notation "N" => Fintype.card I
local notation "BW" => Finset.card (Spine.dark χ univ)
local notation "PW" => darkQuota χ G
local notation "R₀" => (Finset.card (Spine.dark χ univ)+1)
local notation "D₀" => (darkQuota χ G+1)
local notation "art" => picture z₀ lo hi (Finset.card (Spine.dark χ univ)+1) (darkQuota χ G+1)
local notation "cut₀" => min (lo+1) (len z₀)

variable {g₁ : Stack} {o : Mem ℕ} {order : Mem (ℕ × ℕ)} {M : Mem Stack}
  (pg : Programmed (I:=I) (F:=F) K owner f ρ G e o (w.R K f) (w.V K f) (w.X K f) (w.D K f) w.vec w.label
    (w.sheet K f) p (J₁++J₂) W χ)
  (timeline : Index.Presents order 0 (J₁++J₂))
  (mark₀ : ∀ k ∈ G, lo ≤ w.first (chair order o e k) ∧ w.first (chair order o e k) < hi ∧
    w.width ≤ chair order o e k)


variable (slice : Pointers w a b) (loc : Located w)

theorem restrict_signs (b : n ≤ m) (z : Strip) : signs z n ⊆ signs z m :=
  filter_subset_filter _ (range_mono b)

include st
theorem step_sign (m : i ∈ signs z₀ (len z₀)) :
    i ∈ w.via ∧ anchor z₀ i = i ∧ color z₀ (w.ptr i) = true := by
  obtain ⟨t,p⟩ := mem_filter.mp m
  simp only [emit,Bool.and_eq_true,decide_eq_true_eq] at p
  have h : i ∈ w.via := mem_Ico.mpr ⟨p.1.1,(mem_range.mp t).trans_eq st.len⟩
  exact ⟨h,p.1.2,by rw [← st.ptr _ h]; exact p.2⟩

include s loc

theorem pin_separate (m : i ∈ signs z₀ (len z₀)) (t : j ∈ signs z₀ (len z₀))
    (h : i < j) : w.ptr i ≠ w.ptr j := by
  intro e
  obtain ⟨u,d,_⟩ := step_sign st m
  obtain ⟨v,c,_⟩ := step_sign st t
  have p := (loc.box s st u).unique
  have q := (loc.box s st v).top
  rw [d,edge,st.ptr _ u,e] at p
  rw [c,edge,st.ptr _ v] at q
  exact h.ne ((p j (mem_Ico.mpr ⟨h.le,q⟩)).symm.trans c)

theorem pin_inj : Set.InjOn w.ptr (signs z₀ (len z₀)) := by
  intro i m j t e
  rcases lt_trichotomy i j with l|l|l
  · exact (pin_separate s st loc m t l e).elim
  · exact l
  exact (pin_separate s st loc t m l e.symm).elim

include p₀ foot pg

theorem all_signs : (signs z₀ (len z₀)).card ≤ R₀ := by
  rw [← card_image_of_injOn (pin_inj s st loc)]
  apply le_trans _ ((dark_count p₀ st pg).trans (Nat.le_succ _))
  apply card_le_card
  intro i m
  obtain ⟨j,u,rfl⟩ := mem_image.mp m
  obtain ⟨v,_,d⟩ := step_sign st u
  exact mem_filter.mpr ⟨at_pin s foot v,d⟩

include timeline mark₀

theorem some_signs : (signs z₀ cut₀).card ≤ D₀ := by
  have d := restrict_signs (min_le_right (lo+1) (len z₀)) z₀
  rw [← card_image_of_injOn ((pin_inj s st loc).mono d)]
  have b : (signs z₀ cut₀).image w.ptr ⊆ insert (w.ptr lo) (early w lo ink₀) := by
    intro i m
    obtain ⟨j,u,rfl⟩ := mem_image.mp m
    obtain ⟨v,_,q⟩ := step_sign st (d u)
    have h := (mem_range.mp (mem_filter.mp u).1).trans_le (min_le_left ..)
    by_cases e : j = lo
    · exact mem_insert.mpr (.inl (congrArg _ e))
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_filter.mpr ⟨at_pin s foot v,q⟩,
      (foot.left _ v).trans_lt ((s.starts _ (s.inside v)).2.2.trans_lt (by omega))⟩)
  exact (card_le_card b).trans ((card_insert_le ..).trans (Nat.succ_le_succ
    (early_bound s p₀ st pg timeline mark₀)))

theorem located_guide (p : 2 ≤ lo) (q : hi ≤ w.width)
    (y : ∀ i ∈ w.pegs, lo ≤ w.first i → w.first i < hi → w.first i = lo) :
    Guide w z₀ lo hi R₀ D₀ := by
  refine ⟨p,q,Nat.succ_le_succ (Nat.sub_le ..),all_signs s p₀ st foot pg loc,
    some_signs s p₀ st foot pg timeline mark₀ loc,?_,?_,?_,fun _ t _ => y _ t,?_⟩
  · intro i m
    have h := loc.box s st m
    exact ⟨h.left,h.top,h.cap⟩
  · intro i m
    have h := loc.box s st m
    exact ⟨h.own,h.printed⟩
  · intro i m
    have h := loc.box s st m
    exact ⟨h.link,h.next⟩
  intro i u j v
  obtain ⟨t,e,_⟩ := step_sign st u
  have z := (loc.box s st t).unique
  rw [e] at z
  exact z _ v

end NR15.Root.Roll
