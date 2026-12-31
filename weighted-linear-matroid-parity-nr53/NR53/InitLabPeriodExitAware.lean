import NR53.InitLabPeriodExitUnion
import NR53.RestartNames
import NR53.RouteSpan
import NR53.RestartAligned
import NR53.BandsRestart
import NR53.RescanState
import NR53.RepairChildren
import NR53.RestitchPriority
import NR53.InitLabPeriodLaunchInput
import NR53.ArchiveTail
import NR53.CountReload
import NR53.PrefixRounds
import NR53.RescanSize

/-! A new positive frame adds its length exactly once and retains all old pointers, including the terminal pair. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Front Phys Wedge Refill
open scoped Classical

section
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p T cap : ℕ}
  {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {i j k : Fin n} {x : Refill.File F} {L A B : Set (Fin n)}
namespace Bound
namespace Sight
variable {y z : Fin n → Refill.Cell F}

section
variable {a j₀ i₀ : ℕ} {t : ℤ} {u : F} {v : Front.Data F}
  {h : Pile F} {g : Refill.Cell F}

theorem length_saved (l : d ≤ h.2.1) :
    lengthAt (Pile.add h a j₀ u v i₀) (d+1) = lengthAt h d := by
  cases d with
  | zero => simp [lengthAt,Pile.add,store]
  | succ d =>
    have e : h.2.1 - (d+1) ≠ h.2.1 := by omega
    simp [lengthAt,Pile.add,store,Nat.add_sub_add_right,e]

theorem pin_saved (l : d ≤ g.2.2.2.1) (r : ℕ) :
    pin (r,t,Pile.add g.2.2 a g.1 u v i₀) (d+1) = pin g d := by
  cases d with
  | zero => simp [pin,Pile.add,store]
  | succ d =>
    have e : g.2.2.2.1 - (d+1) ≠ g.2.2.2.1 := by omega
    simp [pin,Pile.add,store,Nat.add_sub_add_right,e]

theorem path_saved (l : d ≤ h.2.1) :
    pathLength (Pile.add h a j₀ u v i₀) (d+1) = a + pathLength h d := by
  induction d with
  | zero => rw [path_next,path_zero,path_zero,zero_add,add_zero];rfl
  | succ d ih =>
    have b : d ≤ h.2.1 := Nat.le_of_succ_le l
    rw [path_next,ih b,length_saved b,path_next,add_assoc]

end

/-! Advance every witness below the new common edge by a single level. -/
section

structure Raised (y z : Fin n → Refill.Cell F) (L : Set (Fin n)) (j : Fin n) (a : ℕ) :
    Prop where
  top : ∀ i ∈ L, pin (z i) 0 = j.val
  height : ∀ i ∈ L, (z i).2.2.2.1 = (y i).2.2.2.1 + 1
  past : ∀ i ∈ L, ∀ d ≤ (y i).2.2.2.1, pin (z i) (d+1) = pin (y i) d
  lengths : ∀ i ∈ L, ∀ d ≤ (y i).2.2.2.1,
    pathLength (z i).2.2 (d+1) = a + pathLength (y i).2.2 d

variable {a : ℕ} {l : ℤ}

theorem Raised.readable (v : Raised y z L j a) (u : Readable y L) (s : j ∈ L) :
    Readable z L := by
  constructor
  intro i r d b
  cases d with
  | zero => exact ⟨j,s,v.top _ r⟩
  | succ d =>
    rw [v.height i r] at b
    have q := Nat.le_of_succ_le_succ b
    obtain ⟨k,h,t⟩ := u.localPin i r d q
    exact ⟨k,h,(v.past i r d q).trans t⟩

theorem Raised.member (v : Raised y z L j a) (r : i ∈ L) :
    i ∈ onLevel z (d+1) k ↔ i ∈ onLevel y d k := by
  simp only [onLevel,Set.mem_ofPred_eq,v.height i r,Nat.add_le_add_iff_right]
  exact and_congr_right (fun h => by rw [v.past i r d h])

theorem RecordedPaths.rise (u : RecordedPaths y α) (v : Raised y z α.zone j l.toNat)
    (s : j ∈ α.zone) : RecordedPaths z (.stretchBy l α) := by
  have t := v.readable u.toReadable s
  refine ⟨t,?_⟩
  intro γ cap i T q
  cases q with
  | here h b => exact t.here h b
  | under f body =>
    obtain ⟨d,k,m,h,p,b⟩ := u.trace body
    refine ⟨d+1,k,m,(v.member body.mem).mpr h,?_,(card_le_card (Bands.rows_sub ?_)).trans b⟩
    · rw [v.lengths i body.mem d h.1]
      omega
    exact fun _ e => ⟨e.1,(v.member e.1).mp e.2⟩

end

/-! The file update implements the exact depth and pointer recurrence. -/
section

def snapshot (x : Refill.File F) (n o : ℕ) (i : Fin n) := x.cell i.val o

variable {π p₀ s : Fin n → ℤ} {l : ℤ} {v : Fin n → F} {r₀ : Bool}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {P₀ : FamilyOut F (Fin n)}

theorem write (e : (Refill.tag x n).Known o L π p₀ s l j v A₀) :
    Raised (snapshot x n o) (snapshot x n (o+1)) L j l.toNat := by
  constructor
  · intro i h
    unfold snapshot
    rw [Refill.update e h]
    rfl
  · intro i h
    unfold snapshot
    rw [Refill.update e h]
    rfl
  · intro i h d q
    unfold snapshot at q ⊢
    rw [Refill.update e h]
    exact pin_saved q _
  intro i h d q
  unfold snapshot at q ⊢
  rw [Refill.update e h]
  exact path_saved q

end

/-! Trace the exact partial file after each disjoint branch and after each raised edge. -/
section
variable {π p₀ s : Fin n → ℤ} {l : ℤ} {v : Fin n → F} {r₀ : Bool}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {P₀ : FamilyOut F (Fin n)}

section
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name p S) n}

set_option maxHeartbeats 1100000 in
theorem from_tape (t : Spin.Taped (Refill.tag x n).Known r₀ o α π p₀ s P₀ A₀)
    (label₀ : ∀ i, x.root i.val = (Recording.label τ i).val)
    (pair₀ : α.Pairs (Restart.realPair τ))
    (empty : ∀ i ∈ α.zone, x.cell i.val o = x.seed i.val) :
    RecordedPaths (snapshot x n (o+α.nodes)) α := by
  induction t with
  | void => exact .void _
  | @pair o i j π p₀ s ne _ _ =>
    have a := Restart.realPair.labels pair₀
    apply RecordedPaths.pair
    intro k h
    change (x.cell k.val o).1 = j.val ∧ (x.cell k.val o).2.2.2.1 = 0
    rw [empty _ h]
    refine ⟨?_,rfl⟩
    change x.root k.val = _
    rw [label₀]
    rcases h with rfl|r
    · exact congrArg Fin.val a.1
    rw [show k = i from r]
    exact congrArg Fin.val a.2
  | @merge o α β _ _ _ _ _ _ _ l r g a b =>
    rw [Spin.Structure.nodes,← Nat.add_assoc]
    have u := a pair₀.1 (fun _ z => empty _ (.inl z))
    have v := b pair₀.2 (fun _ z =>
      (Refill.after l.span (Nat.le_add_right _ _) (Set.disjoint_left.mp g.symm z)).trans
        (empty _ (.inr z)))
    exact (u.copy (fun _ z =>
      Refill.after r.span (Nat.le_add_right _ _) (Set.disjoint_left.mp g z))).merge v g
  | raise _ _ h _ _ _ _ _ _ e a =>
    rw [Spin.Structure.nodes,← Nat.add_assoc]
    exact (a pair₀ empty).rise (write e) h
  | adjust _ _ _ a => exact a pair₀ empty

/-! The outside axes of a rebuilt surface remain outside every witnessed cell, including at its terminal pair. -/
theorem external_label (u : i ∉ Restart.realm τ) : Recording.label τ i ∉ Restart.realm τ := by
  obtain ⟨a,rfl|rfl⟩ := Restart.external u
  · rw [Restart.unit_label]; exact Restart.gate_out _ _
  rw [Restart.gate_label]
  exact Restart.gate_out _ _

theorem complete (t : Spin.Taped (Refill.tag x n).Known r₀ 0 α π p₀ s P₀ A₀)
    (label₀ : ∀ i, x.root i.val = (Recording.label τ i).val)
    (pair₀ : α.Pairs (Restart.realPair τ)) (end₀ : x.count = α.nodes)
    (area : α.zone = Restart.realm τ) (q : Sight γ cap i α T) :
    Reached (snapshot x n x.count) Set.univ γ cap i T := by
  rw [end₀,← Nat.zero_add α.nodes]
  have v := from_tape t label₀ pair₀ (fun _ _ => rfl)
  apply (v.trace q).enlarge (Set.subset_univ _)
  rintro j m d k ⟨_,h,g⟩
  by_contra z
  have e := Refill.after t.span (Nat.zero_le _) z
  change d ≤ (x.cell k.val (0+α.nodes)).2.2.2.1 at h
  rw [e] at h
  change d ≤ 0 at h
  rw [Nat.eq_zero_of_le_zero h] at g
  change (x.cell k.val (0+α.nodes)).1 = j.val at g
  rw [e] at g
  change x.root k.val = _ at g
  rw [label₀] at g
  rw [area] at m z
  exact external_label z ((Fin.ext g).symm ▸ m)

end

/-! The final saved pointers are the cabinet labels at each depth. -/
def Found (u : Cabinet F) (γ : Fin n → Bool) (T cap : ℕ) (i : Fin n) :=
  ∃ d, ∃ j : Fin n, i ∈ Bands.Level.cell u d j ∧ pathLength (u.2 i.val) d ≤ T ∧
    (Bands.rows γ (Bands.Level.cell u d j)).card ≤ cap

theorem projected {u : Cabinet F} (w : x.width = n)
    (head : u.1.1.1.1.2.1 = x.heads) (towers : u.2 = x.towers)
    (e : Reached (snapshot x n x.count) Set.univ γ cap i T) :
    Found u γ T cap i := by
  have h (k : Fin n) : u.2 k.val = (snapshot x n x.count k).2.2 := by
    rw [towers,File.towers,tab_in _ _ (k.isLt.trans_eq w.symm),
      File.line,tab_in _ _ (k.isLt.trans_eq w.symm)]
    rfl
  have p (k : Fin n) : u.1.1.1.1.2.1 k.val = (snapshot x n x.count k).1 := by
    rw [head,File.heads,tab_in _ _ (k.isLt.trans_eq w.symm),
      File.line,tab_in _ _ (k.isLt.trans_eq w.symm)]
    rfl
  obtain ⟨d,j,_,b,q,r⟩ := e
  have g : Bands.Level.cell u d j = onLevel (snapshot x n x.count) d j := by
    ext k
    simp only [Bands.Level.cell,onLevel,Set.mem_ofPred_eq,Bands.Level.label,
      Bands.Level.depth,pin,h,p]
  rw [Set.univ_inter] at r
  refine ⟨d,j,?_⟩
  rw [g,h]
  exact ⟨b,q,r⟩

end

end Sight
end Bound
end

/-! Witnesses of local visibility persist on the clean surface with the original answer and the real-pair address table. -/
namespace Bound
namespace ExitFile
open Restart Ordinary Front Phys.Bands Skew Skew.Hubs
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Refill.File F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}
variable {c : Mem F} {y : Package F} {M : Grid F}
variable {T cap : ℕ} {γ : Fin n → Bool}

def state (p : ℕ) (l : Ordinary.Answer) (y : Package F) : State F :=
  (l,Restart.attach p (Restart.clean y))

theorem shade (y : Package F) (l : Ordinary.Answer) (p n : ℕ) :
    Repair.shade n (Branched.start (state p l y).2.1.1 0) = rowBits n y.1.rows :=
  Restart.side_eq _ _

theorem found (f : AlignedFile A w L J S l τ y α q P₀ A₀ H)
    (e : Sight γ cap i α T) :
    Sight.Found (Branched.start (state p l y).2.1.1 0) γ T cap i :=
  Sight.projected (x:=(Restart.clean y).1) f.clean.size rfl rfl
    (Sight.complete f.clean.order.kept.taped f.clean.label f.clean.pairs f.clean.count
      f.clean.area e)

theorem rebuilt (f : AlignedFile A w L J S l τ y α q P₀ A₀ H) :
    Rebuilt A w L J S l (Restart.clean y) :=
  ⟨n,τ,α,_,P₀,A₀,_,f.clean⟩

/-! Clearing dormant entries keeps every price comparison used by the rebuilding order. -/
section
open Restitch

theorem clean_favor (i : Fin n) (o : ℕ) :
    favored (Restart.clean y).1 n i o ↔ favored y.1 n i o := by
  induction o with
  | zero => rfl
  | succ o ih =>
    rw [favored,favored]
    by_cases e : Selected y.1 n o i
    · rw [ite_eq_left (show Selected (Restart.clean y).1 n o i from e),ite_eq_left e]
      rfl
    rw [ite_eq_right (show ¬Selected (Restart.clean y).1 n o i from e),ite_eq_right e]
    exact ih

theorem clean_extent (i : Fin n) (o : ℕ) :
    Restitch.extent (Restart.clean y).1 n i o = Restitch.extent y.1 n i o := by
  induction o with
  | zero => rfl
  | succ o ih =>
    rw [Restitch.extent,Restitch.extent]
    by_cases e : Selected y.1 n o i
    · rw [ite_eq_left (show Selected (Restart.clean y).1 n o i from e),ite_eq_left e]
      rfl
    rw [ite_eq_right (show ¬Selected (Restart.clean y).1 n o i from e),ite_eq_right e]
    exact ih

theorem clean_price (f : AlignedFile A w L J S l τ y α q P₀ A₀ H)
    (e : i ∈ α.zone) (o : ℕ) : (Restart.clean y).1.price n o i = y.1.price n o i := by
  induction o with
  | zero =>
    change leafFees n (cleanFile y.1 y.2.2).table i = leafFees n y.1.table i
    rw [fees_read f.marks f.board.size,maskFee,ite_eq_right (real_active τ (f.area ▸ e))]
  | succ o ih =>
    unfold Refill.File.price at ih ⊢
    change ((Restart.clean y).1.write i.val o ((Restart.clean y).1.cell i.val o)).2.1 =
      (y.1.write i.val o (y.1.cell i.val o)).2.1
    have s : (Restart.clean y).1.flags = y.1.flags := rfl
    simp only [Refill.File.write,s]
    split <;> simp only [ih]

theorem priority (f : AlignedFile A w L J S l τ y α q P₀ A₀ H) (v : Restitch.Priority y.1 n) :
    Restitch.Priority (Restart.clean y).1 (Restart.clean y).1.width := by
  rw [f.clean.size]
  intro o t j b i h₀ u d₀ nz z
  have span := f.order.kept.taped.span
  have l : o < 0 + α.nodes := by rw [zero_add,← f.count];exact t
  obtain ⟨k,a,r⟩ := span.active o (Nat.zero_le _) l
  have p : k = j := Fin.ext (a.symm.trans b)
  subst k
  have m : i ∈ α.zone := span.inside _ (Nat.zero_le _) l i h₀
  have t' : j ∈ α.zone := span.inside _ (Nat.zero_le _) l j r
  rw [clean_favor] at u ⊢
  rw [clean_price f m,clean_price f t'] at d₀
  rw [clean_extent,clean_extent] at z
  exact v o t j b i h₀ u d₀ nz z

end

/-! A cleaned and indexed archive supplies the original feasibility proof, the room inequalities, and all pile bounds at the same scale. -/
section
open Substitute.Pool Phase
variable {a : Settings} {A₁ : Mat F a.1.1 a.1.2} {w₁ : Fin a.1.2 → ℤ}
  {L₁ : Prices a.1.1 h} {J₁ : Selection a.1.2} {S₁ : Selection a.1.1}
  {τ₁ : Reprice.Task (Ordinary.Name a.1.2 S₁) n} {N : ℕ}

theorem current
    (f : AlignedFile A₁ w₁ L₁ J₁ S₁ l τ₁ y α q P₀ A₀ H) (v : Restitch.Priority y.1 n)
    (feas : Feasible A₁ w₁ L₁ J₁ S₁) (entry : S₁.card ≤ a.2.1.2)
    (row : 14*y.1.rows+5 ≤ a.2.1.1^12) :
    Current a A₁ w₁ L₁ (state a.1.2 l y) := by
  have e : selected a (state a.1.2 l y) = J₁ :=
    Finset.ext (fun i => chosen_iff.trans (f.mask.pair i))
  have t : live a (state a.1.2 l y) = S₁ :=
    Finset.ext (fun i => chosen_iff.trans (f.mask.one i))
  have b := rebuilt f
  have z := priority f v
  constructor
  · rwa [e,t]
  · rw [e,t];exact b.attach_full z
  · exact b.attach_bands z
  · exact Rounds.summed_after (Restart.clean y)
  · change 5*y.1.rows ≤ _
    omega
  · rwa [t]

theorem room (row : 14*y.1.rows+5 ≤ a.2.1.1^12) (scale : a.2.1.1^12 ≤ N)
    (span : 13*(y.1.width+1) ≤ N) (page : 2*(y.1.width+7*y.1.rows+3) ≤ N)
    (main : a.1.2+a.1.1+y.1.width+1 ≤ N) :
    Rescan.Room a (state a.1.2 l y) N :=
  ⟨row,scale,span,page,main⟩

end

/-! Visibility depends only on the two stored addresses of a pair. Any layout with the same addresses has the same witnesses. -/
section
variable {old newer : Mem Bool}

theorem aware (f : AlignedFile A w L J S l τ y α q P₀ A₀ H)
    (view : ∀ i : Fin p, old i.val ≠ newer i.val → ∃ b,
      Sight (rowBits n y.1.rows) cap ((Branched.layout τ).leg (i,b)) α T)
    {U : Selection d} :
    ∀ a : Layout p U (width (state p l y)), Names a (state p l y).2.1.2.2 →
      ∀ i : Fin p, old i.val ≠ newer i.val → ∃ b,
        Sight.Found (Branched.start (state p l y).2.1.1 0)
          (Repair.shade (width (state p l y)) (Branched.start (state p l y).2.1.1 0))
          T cap (a.leg (i,b)) := by
  have t := f.board.size
  subst n
  intro a named i c
  obtain ⟨b₀,z⟩ := view i c
  have e : a.leg (i,b₀) = (Branched.layout τ).leg (i,b₀) := by
    apply Fin.ext
    cases b₀
    · exact (named.tip i).symm.trans (f.listed.tip i)
    exact (named.other i).symm.trans (f.listed.other i)
  refine ⟨b₀,?_⟩
  rw [shade,e]
  exact found f z

end

end ExitFile
end Bound

end NR53.Branched.Rescan.Period
