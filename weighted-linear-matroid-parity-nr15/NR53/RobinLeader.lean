import NR53.GullResult

/-! Restore the original priority array after a scan. Comparisons only concern passive members of one next group. -/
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
open Reserve.Borders
variable {x₀ : Cabinet F} {D₆ : ℕ} {i₆ j₆ k₆ : Fin n}
  {b₆ : Borders.Task F} {f₆ : Fin n → Fin n} {A₆ : Finset (Fin n)}
  {z₆ : Reserve.Shelf}
variable {a₆ : Kit F} {D₇ : ℕ} {o₆ : InOrder w x₀ D₆ a₆}
variable {j₇ : Fin n} {a₇ : Kit F} {b₇ : Borders.Board}
variable {bs : Borders.Lines} {a₈ : Kit F} {C₈ C₉ : ℕ}
variable {order₉ : Bins} {r₉ : w.Docket} {x₉ : Fin n} {N₉ D₉ : ℕ}
variable {κ₈ κ₉ : Mem ℕ} {ν : Fin n → ℕ} {ℓ₁ : ℕ}

section

include y in
theorem transfer_priorities (a : y.Memorized ν c.award old)
    (b : y.PeakPins c.award old names) :
    y.Memorized ν c.base old ∧ y.PeakPins c.base old names := by
  have t (i j : Fin n) (u : y.parts.ofAxis i = y.parts.ofAxis j)
      (r : y.guide.velocity i = 1) (q : y.guide.velocity j = 1)
      (e : c.award i.val ≤ c.award j.val) : c.base i.val ≤ c.base j.val := by
    rw [award,w.award_read c.valid,w.award_read c.valid] at e
    exact w.award_inherit y c.base i j u r q e
  refine ⟨⟨a.saved,?_⟩,?_⟩
  · intro i N p d r f
    obtain ⟨j,u,m,l,v⟩ := a.largest _ _ p d r f
    exact ⟨j,u,m,t _ _ u r m l,v⟩
  intro i u
  obtain ⟨j,s,h,k,m⟩ := b i u
  exact ⟨j,s,h,k,t _ _ s.symm u.1 h.1 m⟩

end

/-! For every group meeting the active set, choose its first active rank in the proof. -/
theorem first_at (a : ∃ j, w.guide.active j ∧ w.parts.ofAxis j = w.parts.ofAxis i)
    (ν : Fin n → ℕ) : ∃ j, w.FirstIn ν i j := by
  let z := univ.filter fun j => w.guide.active j ∧ w.parts.ofAxis j = w.parts.ofAxis i
  obtain ⟨j,g,r⟩ := a
  have h : z.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,g,r⟩⟩
  obtain ⟨k,l,p⟩ := exists_min_image z ν h
  have e := (mem_filter.mp l).2
  refine ⟨k,e.1,w.same_cluster.mp e.2,?_⟩
  rintro ⟨u,q,d,f⟩
  exact d.not_ge (p _ (mem_filter.mpr ⟨mem_univ _,q,f⟩))

theorem passive_start (q : w.guide.velocity i = 1) (ν : Fin n → ℕ) :
    ∃ j, w.FirstIn ν i j := by
  obtain ⟨_,j,f,g⟩ := w.endTime.toOriented.rises q
  exact first_at ⟨j,g,f⟩ ν

theorem saved_parent (p : w.Memorized ν baseKey old)
    (e : w.savedAt old i) (h : w.FirstIn ν i j₀) :
    w.ParentCode ν (ν j₀) i (old i.val) :=
  p.saved i _ h.before ⟨j₀,h.active,Nat.lt_succ_self _,w.same_cluster.mpr h.same⟩ e.1 e.2

/-! The first nonzero predecessor is unique and always denotes a live name or the source. -/

theorem parent_name (a : w.ParentCode ν N i k) :
    k = 1 ∨ ∃ j : Fin n, w.guide.active j ∧ k = j.val+2 := by
  rcases a with ⟨rfl,_⟩|⟨_,j,h,_,rfl,_⟩
  · exact .inl rfl
  exact .inr ⟨j,h,rfl⟩

/-! The chosen passive coordinate maximizes priority over all earlier contacts, even if most contacts are not retained. -/
theorem group_peak (h : Ranked w.guide ν) (p : w.Memorized ν baseKey old)
    (q : w.PeakPins baseKey old names) (a : w.guide.active i) :
    ∃ j : Fin n, w.parts.ofAxis j = w.parts.ofAxis i ∧
      names (w.guide.stage.pin i).val = j.val ∧ w.savedAt old j := by
  obtain ⟨k,r⟩ := first_at (w:=w) (i:=i) ⟨i,a,rfl⟩ ν
  have e := w.same_cluster.mpr r.same
  have b : w.BeforePart ν (ν k) k := (FirstIn.replace w r e.symm).before
  obtain ⟨j,l,d,u,g⟩ := w.saved_pick h p r.active b (q.indexed w)
  rw [show w.guide.stage.pin i = w.guide.stage.pin k from congrArg Subtype.val e.symm]
  refine ⟨j,l.trans e,d,u,?_⟩
  rcases parent_name g with e|⟨_,_,e⟩ <;> omega

end NR53.Front.Look.ScanEnv
