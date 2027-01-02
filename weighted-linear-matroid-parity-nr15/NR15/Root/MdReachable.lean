import NR15.Root.MdWatching
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Rank
open NR53 NR53.Nested NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred.Ledger
open NR53.Wedge.Spin.Deferred.Ledger.Masks
open NR53.Phys NR53.Repair NR53.Repair.Actual NR53.Postorder
open Matrix Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b a M t u k q r : ℕ} {A : Assay F} {c : Duo F}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ} {D : ℕ}
  {N₀ H₀ M₀ D₀ d₀ : ι → ℕ} {e : Fin n ↪ Fin d}


open Branched Branched.Reduce Palette Pack Split Split.Pages Split.Pages.LocalPath
open Contacts.Remap.Runs
variable {ρ : ℕ} {v : Raw} {lit p : Mem Bool} {s : Pack.Strip} {C : Call F}


theorem tallies (a : k < s.table.1) : s.boundary (tip s.table k) = true := by
  have y := ((enumerate_spec s.boundary s.count).valid k a).2
  rwa [← tip_final (w:=enumerate s.boundary s.count) a] at y

theorem unique {l o : ℕ} (g : Fusion v n lit p)
    (a : k < v.plan.1) (r : l < v.plan.1) (s : v.route.origin (tip v.plan k) = o)
    (t : v.route.origin (tip v.plan l) = o) : k = l := by
  have b := g.sorted.blocks
  have q : tip v.plan k = tip v.plan l :=
    ((g.route.fromAt _ (b.room a)).2.symm.trans (congrArg v.route.dest (s.trans t.symm))).trans
      (g.route.fromAt _ (b.room r)).2
  rcases lt_trichotomy k l with x|x|x
  · exact ((lt_of_lt_of_le (b.ordered x r) (b.lower r)).ne q).elim
  · exact x
  exact ((lt_of_lt_of_le (b.ordered x a) (b.lower a)).ne q.symm).elim

theorem reachable (g : Fusion v n lit p) (i : ℕ) :
    #((range v.plan.1).filter fun k => v.bit (tip v.plan k) i = true)
      ≤ #(stack v.upper i) + #(stack v.lower (v.old i)) := by
  apply le_trans _ ((card_union_le _ _).trans (add_le_add
    (card_image_le (f:=v.route.dest) (s:=stack v.upper i))
    (card_image_le (f:=fun j => v.route.dest (v.upper.count+j)) (s:=stack v.lower (v.old i)))))
  apply card_le_card_of_injOn (tip v.plan)
  · intro k h
    obtain ⟨d,q⟩ := mem_filter.mp h
    have e := mem_range.mp d
    have r := (g.route.fromAt _ (g.sorted.blocks.room e)).2
    rcases g.last_row e with ⟨l,u,t⟩|⟨l,u,t⟩
    · have b := g.high.ranges.blocks.room u
      rw [read_high g.route t b] at q
      rw [t] at r
      exact mem_union_left _ (mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr b,q,tallies u⟩,r⟩)
    · rw [read_low g.route t] at q
      rw [t] at r
      exact mem_union_right _ (mem_image.mpr ⟨_,mem_filter.mpr
        ⟨mem_range.mpr (g.low.ranges.blocks.room u),q,tallies u⟩,r⟩)
  intro k h l a z
  exact unique g (mem_range.mp (mem_filter.mp h).1) (mem_range.mp (mem_filter.mp a).1)
    (congrArg _ z) rfl

def height (v : Raw) (M H : ℕ) :=
  2*(M*M) ≤ H → ∀ i < v.span,
    #(stack v.upper i) + #(stack v.lower (v.old i)) ≤ H

theorem short (g : Fusion v n lit p)
    (z : (C.assay (sheet v v.plan)).Accepted) (h : height v M H) (l : 2*(M*M) ≤ H) :
    Canvas.Short (C.assay (sheet v v.plan)).batch H := by
  obtain ⟨_,_,_,y⟩ := z
  refine ⟨y.sound,?_⟩
  intro i e
  by_cases q : C.src i < v.span
  · apply le_trans _ ((reachable g _).trans (h l _ q))
    apply card_le_card
    intro k w
    obtain ⟨a,t⟩ := mem_filter.mp w
    have b := (reused_in (endings v.plan (masks (sheet v v.plan))) (m:=v.span) (f:=C.src)
      (show k < v.plan.1 from mem_range.mp a) (show i < C.size from e)).mp t
    rw [endings,tab_in _ _ (show k < v.plan.1 from mem_range.mp a),g.read (g.sorted.blocks.room (mem_range.mp a)) q] at b
    exact mem_filter.mpr ⟨a,b.2⟩
  have d : Canvas.visits (C.assay (sheet v v.plan)).batch i = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro k w
    obtain ⟨a,t⟩ := mem_filter.mp w
    exact q ((reused_in (endings v.plan (masks (sheet v v.plan))) (m:=v.span) (f:=C.src)
      (show k < v.plan.1 from mem_range.mp a) (show i < C.size from e)).mp t).1
  rw [d,card_empty];omega

def effort (C : Call F) := #((range C.size).filter fun i => C.chosen i)

structure Margins (v : Raw) (N H M : ℕ) : Prop where
  pos : 1 ≤ H
  cap : H*H ≤ N
  span : v.span ≤ N
  depth : v.plan.1 ≤ 64*(H*H)
  count : v.count ≤ 64*N
  high : height v (8*M) (64*H)

theorem Margins.admit (s : Margins v N H M) (g : Fusion v n lit p)
    (size : C.size ≤ 4*N) (z : (C.assay (sheet v v.plan)).Accepted)
    (r : effort C ≤ d) (x : d ≤ 128*(H*H)) :
    Admissible (C.assay (sheet v v.plan)) (4096*N) (64*H) (8*M) d := by
  refine ⟨z,⟨?_,?_,le_rfl,?_⟩,short g z s.high,r⟩
  · change effort C + 2*v.plan.1 + 1 ≤ _
    have u := s.pos
    have t := s.depth
    simp only [show 64*H*(64*H) = 4096*(H*H) by ring]
    have : 0 < H * H := by positivity
    omega
  · change C.size + 2*v.plan.1 + 1 ≤ _
    have u := s.pos
    have t := s.depth
    have y := s.cap
    have : 0 < H * H := by positivity
    omega
  · rw [show 64*H*(64*H) = 4096*(H*H) by ring]
    exact Nat.mul_le_mul_left _ s.cap

theorem Margins.cost (s : Margins v N H M) :
    charge (sheet v v.plan) ≤ ((64*H*(64*H):ℕ):ℝ)*(4096*N) := by
  have u := s.pos
  have x : 1 ≤ H*H := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have y := x.trans s.cap
  unfold Masks.charge Sheet.total
  change (v.count:ℝ)+((v.plan.1*v.span:ℕ):ℝ)+(v.plan.1:ℝ)+1 ≤ _
  have j : v.count + v.plan.1*v.span + v.plan.1 + 1 ≤ (64*H*(64*H))*(4096*N) := by
    have a := s.count
    have b := s.depth
    have c := Nat.mul_le_mul b s.span
    have f := Nat.mul_le_mul_right N x
    have g := Nat.mul_le_mul_left (H*H) y
    rw [show 64*H*(64*H)*(4096*N) = 16777216*(H*H*N) by ring]
    rw [Nat.mul_assoc 64] at c
    omega
  exact_mod_cast j

theorem count_tier [NeZero n] {f w : Ids} {κ : Replace.Packet F}
    (v : Watched n κ lit f w N H b M) :
    (tier κ lit f w).table.1 ≤ 4*#(Bands.rowSet n lit)+2+2*f.1+w.1 := by
  refine v.layers.card.trans (Nat.add_le_add_right ?_ _)
  apply le_trans (fences_card κ.1 (edgeBits lit (archiveJob κ)) f)
  apply Nat.add_le_add_right
  rw [← parts_count]
  obtain rfl := v.size
  exact stops_bound (x:=archiveJob κ) v.compact

theorem margins [NeZero n] {f w f₁ w₁ : Ids} {κ κ₁ : Replace.Packet F}
    (g : Fusion v n lit p)
    (r : Watched n κ lit f w N H b M) (r₁ : Watched n κ₁ p f₁ w₁ N H b M)
    (e : v.upper = tier κ lit f w) (e₁ : v.lower = tier κ₁ p f₁ w₁)
    (ha : 1 ≤ H) (hb : b ≤ H) (hn : H*H ≤ N) (hd : v.span = n) (hh : n ≤ N)
    (hr : #(Bands.rowSet n lit) ≤ H*H) (hl : #(Bands.rowSet n p) ≤ H*H)
    (hp : κ.1 ≤ 4*N) (hg : κ₁.1 ≤ 4*N)
    (u : f.1 + w.1 + f₁.1 + w₁.1 ≤ 16*(H*H)) : Margins v N H M := by
  refine ⟨ha,hn,hd.le.trans hh,g.route.count_le.trans ?_,g.route.length.le.trans ?_,?_⟩
  · rw [e,e₁]
    have a := count_tier r
    have d := count_tier r₁
    have : 0 < H*H := by positivity
    omega
  · rw [e,e₁]
    change κ.1 + κ₁.1 ≤ _
    omega
  intro h i l
  rw [e,e₁]
  have a := r.total ⟨i,l.trans_eq hd⟩
  have d := r₁.total ⟨v.old i,g.old i l⟩
  change #(stack (tier κ lit f w) i) ≤ _ at a
  change #(stack (tier κ₁ p f₁ w₁) (v.old i)) ≤ _ at d
  rw [show 2*(8*M*(8*M))=128*(M*M) by ring] at h
  omega

end NR15.Root.Rank
