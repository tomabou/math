import NR53.LarkHead
import NR53.GladeRun
import NR53.GladeSpec

/-! An insertion preserves all previously certified upper bounds on the first rank. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable {a₀ b₀ v₀ v₁ : Delayed.Desk F w.peel.Tops (Fin n)}
  {axis root d h₀ : Fin n} {names : Mem ℕ} {r₀ : Fin n → F} {N : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
variable {extras : Mem Recall.Label} {order : RankMap} {old : Mem ℕ}
open OrderTree.Log.Renew
variable {b₁ b₂ : ℕ} {g₁ : Mem ℕ} {i' : Fin n}
variable {src : Ids} {i₀ i₁ : Fin n}
open Skew.Hubs.Strand
variable {B₀ : ℕ} {b₂' : Fin n → Fin n}
variable {tips : Mem ℕ} {roots : Ids} {stops : ℕ}
open Reserve.Strand
variable {D₀ D₁ : Reserve.Index} {d : Reserve.Shelf} {A : Finset (Fin n)}
  {f : Fin n → Fin n} {b₃ : Mem ℕ} {tables : Reserve.Strand.Routes}
variable {index : Reserve.Strand.Register} {A₁ : Finset (Fin n)} {f₁ : Fin n → Fin n}
variable {a₃ : Filing} {f₂ : Mem ℕ}
variable {top baseKey : Mem ℕ} {lit : Reserve.Index} {raw : Mem (Pile F)}
  {a₄ : Filing} {k₄ : ℕ} {j₀ : Fin n}
open Phys.Uncut Phys.Reader.Collect
variable {a₅ : Filing} {ζ : Pocket F} {M' D' E' : ℕ} {h : Opening c tips roots}
variable {side₀ : Bool} {g₂ : ℕ} {W : Mem ℕ} {i₂ : Fin n} {l₀ : ℕ}
variable {u₄ : Bundle.Directory} {g₄ : Log.Book} {side₁ : Bool} {B₄ : Finset (Fin n)}
  {t₇ : Filing} {handle : Reserve.Shelf}
variable {u₈ : SortedSides} {u₉ : SortedSides} {s₇ : Reserve.Shelf}
variable {k₅ k₆ k₇ M₀ M₁ M₂ i₄ : ℕ} {z₀ : Layers} {b₈ : SplitState}
variable {ρ₁ ρ₂ : Fin n → ℕ} {p₁ p₂ : Mem ℕ} {q₁ q₂ : Mem ℕ} {k₈ : Fin n}
  {j₁ j₂ : Fin n} {v₈ : Reserve.Shelf}

theorem TipValid.pick (h : TipValid w tips) (a : Log.Shows k T g w.dye w.ranksIn ρ₁)
    (p : w.guide.active i) :
    let v := tips (w.guide.stage.pin i).val
    ∃ j, w.guide.active j ∧ w.guide.stage.pin j = w.guide.stage.pin i ∧
      compete g v i.val = j.val+1 ∧ ρ₁ j ≤ ρ₁ i ∧
      ∀ l : Fin n, v = l.val+1 → ρ₁ j ≤ ρ₁ l := by
  dsimp only
  unfold compete
  split
  next e => exact ⟨i,p,rfl,rfl,le_rfl,fun l eq => by omega⟩
  next e =>
    obtain ⟨j,u,b,d⟩ := h _ e
    simp only [d,Nat.add_sub_cancel,tip_address a p u]
    split
    next t => exact ⟨i,p,rfl,rfl,le_rfl,fun l eq =>
      by rw [← show j = l from Fin.ext (Nat.add_right_cancel eq)];exact t.le⟩
    next t => exact ⟨j,u,b,rfl,le_of_not_gt t,fun l eq =>
      by rw [← show j = l from Fin.ext (Nat.add_right_cancel eq)]⟩

/-! A single visit preserves validity and covers one more axis. -/
theorem TipValid.gain (h : TipValid w tips) (a : Log.Shows k T g w.dye w.ranksIn ρ₁)
    (f : Filed w.guide.stage.pin a₃) (i : Fin n) :
    let v := promote g a₃.1 tips i.val
    TipValid w v ∧ (w.guide.active i → CoversTip w ρ₁ v i) ∧
      ∀ t, CoversTip w ρ₁ tips t → CoversTip w ρ₁ v t := by
  by_cases e : w.guide.active i
  · obtain ⟨j,p,u,r,b,d⟩ := h.pick a e
    simp only [promote,(access_log a i).mpr e,ite_true,f.key i,r]
    refine ⟨?_,fun _ => ⟨j,p,u,b,store_same ..⟩,?_⟩
    · intro l
      by_cases q : l = w.guide.stage.pin i
      · rw [q];exact fun _ => ⟨j,p,u,store_same ..⟩
      rw [store_other _ _ (mt Fin.ext q)]
      exact h l
    rintro t ⟨l,g₁,g₂,q,s⟩
    by_cases v : w.guide.stage.pin t = w.guide.stage.pin i
    · rw [v] at s
      exact ⟨j,p,u.trans v.symm,(d l s).trans q,by rw [v,store_same]⟩
    exact ⟨l,g₁,g₂,q,by rw [store_other _ _ (mt Fin.ext v)];exact s⟩
  have f₀ : Log.member g i.val ≠ true := mt (access_log a i).mp e
  simp only [promote,ite_eq_right f₀]
  exact ⟨h,fun t => (e t).elim,fun _ x => x⟩

/-! A traversal promotes the minimum from the initial candidates and every listed active member. -/
theorem TipValid.pass (h : TipValid w tips) (a : Log.Shows k T g w.dye w.ranksIn ρ₁)
    (f : Filed w.guide.stage.pin a₃) (d : Ids)
    (z : ∀ i, Reserve.occurs d i → i < n) :
    let v := NR53.Tape.fold (promote g a₃.1) tips d
    TipValid w v ∧ ∀ i : Fin n, w.guide.active i →
      CoversTip w ρ₁ tips i ∨ Reserve.occurs d i.val → CoversTip w ρ₁ v i := by
  rcases d with ⟨l,r⟩
  induction l with
  | zero =>
    refine ⟨h,fun i _ u => u.resolve_right ?_⟩
    rintro ⟨k,b,_⟩
    exact Nat.not_lt_zero k b
  | succ l ih =>
    have d : r l < n := z _ ⟨l,Nat.lt_succ_self _,rfl⟩
    obtain ⟨e,v⟩ := ih (fun i ⟨j,a,h⟩ => z _ ⟨j,Nat.lt_succ_of_lt a,h⟩)
    obtain ⟨s,m,g₀⟩ := e.gain a f ⟨r l,d⟩
    refine ⟨s,fun i u c => ?_⟩
    rcases c with p|⟨j,b,t⟩
    · exact g₀ _ (v _ u (.inl p))
    change j < l+1 at b
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ b) with q|rfl
    · exact g₀ _ (v _ u (.inr ⟨j,q,t⟩))
    rw [← show (⟨r j,d⟩ : Fin n) = i from Fin.ext t] at u ⊢
    exact m u

/-! In a wide old class a previously active axis cannot be a displacement when it stays active. -/
section

theorem not_pin (w : Look R x P) (a : w.guide.active i)
    (h : w.guide.stage.level i = 2) : w.guide.stage.pin i ≠ i := by
  intro e
  have q := (leader_status w i).mp (e.symm ▸ a : w.guide.active (w.guide.stage.pin i))
  omega

include y in
theorem Scanned.no_detour (p : Scanned u s d₀ T t e j m l)
    (a : w.guide.active i) (h : w.guide.stage.level i = 2) :
    ¬ w.detour y d₀.L i := by
  obtain ⟨_,_,_,q⟩ := p.complete.1
  rintro (d|d|⟨z,b,_⟩)
  · exact (mem_filter.mp d).2.2 a
  · obtain ⟨_,j,r,v,f⟩ := (mem_filter.mp d).2
    exact (w.scan_closed c.ranked c.schedule y.res q).2.1 _ r i (Ne.symm v) f ⟨h,a⟩
  exact not_pin w a h (by rw [← b,w.guide.stage.fixed])

include y in
theorem Scanned.wide_order (p : Scanned u s d₀ T t e j m l)
    (a : w.guide.active i) (h : w.guide.stage.level i = 2) (b : y.guide.active i)
    (q : w.guide.active j₀) (r : w.guide.stage.level j₀ = 2) (v : y.guide.active j₀)
    (z : c.ρ i ≤ c.ρ j₀) : w.nextOrder y d₀ i ≤ w.nextOrder y d₀ j₀ := by
  obtain ⟨_,_,_,u⟩ := p.complete.1
  exact le_of_not_gt fun g => z.not_gt ((w.rank_reflect c.ranked c.schedule y u c.inj
    (p.no_detour y q r) (p.no_detour y a h) v b).mp g)

end

/-! Each unchanged active member is dominated by the old first member, in the new order. -/
section

include y in
theorem Scanned.saved_head (p : Scanned u s d₀ T t e j m l)
    (a : w.guide.active i) (b : y.guide.active i)
    (z : w.guide.stage.pin i = y.guide.stage.pin i)
    (q : w.guide.active j₀) (e : w.parts.ofAxis j₀ = w.parts.ofAxis i)
    (r : c.ρ j₀ ≤ c.ρ i) :
    y.guide.active j₀ ∧ y.guide.stage.pin j₀ = y.guide.stage.pin i ∧
      w.nextOrder y d₀ j₀ ≤ w.nextOrder y d₀ i := by
  by_cases h : w.guide.stage.level i = 2
  · have u : w.guide.stage.pin j₀ = w.guide.stage.pin i := congrArg Subtype.val e
    have d : w.guide.stage.level j₀ = 2 := by
      rw [← w.guide.stage.common j₀,u,w.guide.stage.common,h]
    have m : w.childHub j₀ = w.childHub i := by
      exact (Released.kept w.peel (w.closed _ d)).1.trans
        (u.trans (Released.kept w.peel (w.closed _ h)).1.symm)
    have v : y.guide.stage.pin j₀ = y.guide.stage.pin i := by
      rw [← child_stage y j₀,m,child_stage]
    have f := (other_status y i j₀ v (by rw [← z,← u];exact not_pin _ q d)).mpr (w.grows y i h)
    exact ⟨f,v,p.wide_order y q d f a h b r⟩
  rw [w.sole_cold h a q e]
  exact ⟨b,rfl,le_rfl⟩

end

/-! Only old bins addressed by the edits can have an invalid first member. -/
section

theorem hold_valid (h : ActiveRead w g) (f : Filed w.guide.stage.pin a₃)
    (e : tips k₈.val = i.val+1) :
    holdTip g a₃.1 tips k₈.val =
      if w.guide.active i ∧ w.guide.stage.pin i = k₈ then i.val+1 else 0 := by
  simp only [holdTip,e,Nat.add_sub_cancel,f.key i,Bool.and_eq_true,h i,decide_eq_true_eq,Fin.val_inj]

include y in
theorem dismiss_valid (v : w.HeadsAt ρ₁ tips) (h : ActiveRead y g)
    (a : Filed w.guide.stage.pin a₃) (f : Filed y.guide.stage.pin a₄)
    (d : Ids) (e : ∀ i : Fin n, ¬Reserve.occurs d i.val → w.guide.active i →
      y.guide.active i ∧ w.guide.stage.pin i = y.guide.stage.pin i) :
    TipValid y (dismiss a₃.1 a₄.1 tips g d) := by
  intro k
  rw [dismiss,overWrite_read]
  by_cases b : tips k.val = 0
  · simp only [holdTip,b,ite_self,ne_eq,not_true_eq_false,false_implies]
  obtain ⟨i,o,p,t⟩ := v.valid k b
  rw [hold_valid h f t]
  split
  · split
    next s => exact fun _ => ⟨i,s.1,s.2,rfl⟩
    exact fun u => (u rfl).elim
  next l =>
    have m : ¬ Reserve.occurs d i.val := fun u =>
      l ((keyList_seen ..).mpr ⟨i.val,u,(a.key i).trans (congrArg Fin.val p)⟩)
    obtain ⟨q,r⟩ := e i m o
    exact fun _ => ⟨i,q,r.symm.trans p,t⟩

end

/-! Dominance of the incumbent suffices for every unvisited candidate, even in a touched bin. -/
section

include y in
theorem Scanned.saved_min (p : Scanned u s d₀ T t e j m l)
    (v : w.HeadsAt c.ρ tips) (h : ActiveRead y g) (f : Filed y.guide.stage.pin a₄)
    (a : Mem ℕ) (d : Ids)
    (o : w.guide.active i) (q : y.guide.active i) (r : w.guide.stage.pin i = y.guide.stage.pin i) :
    CoversTip y (w.nextOrder y d₀) (dismiss a a₄.1 tips g d) i := by
  obtain ⟨j,b,d₁,m,t⟩ := v.head i o
  obtain ⟨z,u,e⟩ := p.saved_head y o q r b d₁ m
  rw [r] at t
  exact ⟨j,z,u,e,by rw [dismiss,overWrite_read,hold_valid h f t,ite_eq_left (And.intro z u),t,ite_self]⟩

end

/-! The exact head table can be maintained from any edit cover for labels and activity. -/
section

include y in
theorem Scanned.next_heads (p : Scanned u s d₀ T t e j m l)
    (v : w.HeadsAt c.ρ tips) (a : Filed w.guide.stage.pin a₃)
    (f : Filed y.guide.stage.pin a₄)
    {B₄' : Finset ℕ} (b : Log.Shows k B₄' g y.dye y.ranksIn (w.nextOrder y d₀))
    (r : ListsAxes d A)
    (z : ∀ i ∉ A, w.guide.stage.pin i = y.guide.stage.pin i)
    (u₁ : ∀ i ∉ A, w.guide.active i ↔ y.guide.active i) :
    y.HeadsAt (w.nextOrder y d₀) (settleTips a₃.1 a₄.1 tips g d.1) := by
  have h := access_log b
  have e := dismiss_valid y v h a f d.1 (fun i n q =>
    let m : i ∉ A := mt (r.has i).mpr n
    ⟨(u₁ _ m).mp q,z _ m⟩)
  obtain ⟨c₀,t⟩ := e.pass b f d.1 (fun i o => by
    obtain ⟨j,_,rfl⟩ := (r.hit_iff i).mp o
    exact j.isLt)
  refine ⟨c₀,fun i q => ?_⟩
  have m : CoversTip y (w.nextOrder y d₀) (settleTips a₃.1 a₄.1 tips g d.1) i := by
    apply t i q
    by_cases w₀ : i ∈ A
    · exact .inr ((r.has i).mpr w₀)
    exact .inl (p.saved_min y v h f _ _ ((u₁ i w₀).mpr q) q (z _ w₀))
  obtain ⟨j,b₁,e₁,u₂,v₁⟩ := m
  exact ⟨j,b₁,Subtype.ext e₁,u₂,v₁⟩

end

end NR53.Front.Look.ScanEnv
