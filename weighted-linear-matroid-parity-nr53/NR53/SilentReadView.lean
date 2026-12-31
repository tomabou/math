import NR53.SpliceTipTest

/-! A physical directory contains explicit headers only. An implicit header is either asleep or recovered from one prior name and one old head. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}
open Skew Skew.Hubs Wedge
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) {ρ : Fin n → ℕ} {z : Carried F} {base : Mem ℕ}
  {ds : List Alarm.Record} {d : Alarm.Record}
open Stages Phys Phys.Bands Activity Pilot
open Scope
variable {r : ℕ} {v : Held.Frame F}
variable {v' : Held.Frame F} {s : Pocket F} {i₀ k t : ℕ} {e : Engine F}
variable {a : Film F}
variable {c : Device F} {s' : Pocket F} {z' : Carried F}
open EchoCheck Skew.Hubs.Delayed
variable {q : Reel F} {π : Plan} (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Classical
variable {ρ' : Fin n → ℕ} {A : Posted F (Fin n)} {l : ℕ}
variable {u v₀ : Delayed.Desk F w.peel.Tops (Fin n)}
  {Z₀ : Fin n → Finset w.peel.Free} {i₁ : Fin n} {b : ℕ}
variable {β : ℕ} {s₁ : Reserve.Station F} {Q : Reserve.Index} {j₁ : Fin n}
open Matrix Wedge.Ladder
variable {L : Set (Fin n)} {V : w.afterHubs.Resolution} {N : ℕ}
  {f : Cursor F} {Y : Mem Bool}
open Skew.Hubs.EndTime
variable {old pins names : Mem ℕ} {k₁ : Fin n}
variable {B T : ℕ} {p₀ p₁ : Mem ℕ} {u₀ u₁ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {i₂ : Fin n} {v₁ v₂ : Delayed.Desk F w.peel.Tops (Fin n)}
  {k₂ r₂ t₂ : ℕ}
open OrderTree
variable {J α ω : ℕ} {S T₁ : Finset ℕ} {G G' : OrderTree.Log.Book} {σ : Fin n → Bool}
variable {C : Mem (ℕ × F)} {a₀ : Front.Data F} {m₀ : Stick F}
open Reserve.Splice
variable {extras : Mem ℕ} {M : Table F w.peel.Tops (Fin n)}
variable {tips : Mem ℕ} {g₀ : w.peel.Tops} {s₀ : Strip F}
variable {d₀ : Reserve.Dir} {j₀ : ℕ} {hd₀ : Reserve.Header}

def latentTitle (old pins names : Mem ℕ) (j : ℕ) : Reserve.Header :=
  (pins j,names (old (pins j)),decide (pins j = j))

def DefaultTitle (ρ : Fin n → ℕ) (N : ℕ) (old pins names tips : Mem ℕ)
    (A : Posted F (Fin n)) (g : w.peel.Tops) (h : Reserve.Header) :=
  let j := Reserve.addr w.afterHubs g
  h = (j,0,false) ∨
    w.Begun tips A g ∧ w.PriorName ρ N (old (pins j)) ∧ h = latentTitle old pins names j

def Described (ρ : Fin n → ℕ) (N : ℕ) (old pins names tips : Mem ℕ)
    (A : Posted F (Fin n)) (g : w.peel.Tops) (h raw : Reserve.Header) :=
  if raw.2.1 = 0 then w.DefaultTitle ρ N old pins names tips A g h else raw = h

structure Filed (ρ : Fin n → ℕ) (N : ℕ) (old pins names tips : Mem ℕ)
    (A : Posted F (Fin n)) (M : Table F w.peel.Tops (Fin n)) (d : Reserve.Dir) (k : ℕ) : Prop where
  height : logFactor (Fintype.card w.peel.Tops) ≤ k
  tree : @Union.Represents _ (fun a b => Classical.propDecidable (a=b)) _ (Reserve.addr w.afterHubs) (w.afterHubs.leader M) d.1
  cells : ∀ g, w.Described ρ N old pins names tips A (w.afterHubs.leader M g)
    (Reserve.title (M g)) (d.2 (Reserve.addr w.afterHubs (w.afterHubs.leader M g)))

theorem file_blank (ρ : Fin n → ℕ) (old pins names tips : Mem ℕ)
    (h : logFactor (Fintype.card w.peel.Tops) ≤ k) :
    w.Filed ρ 0 old pins names tips Posted.nil w.afterHubs.blank Reserve.clear k := by
  refine ⟨h,(Reserve.tracks_clear w.afterHubs h).tree,fun g => ?_⟩
  rw [show w.afterHubs.leader w.afterHubs.blank g = g from w.afterHubs.own g]
  exact Or.inl (show Reserve.title (w.afterHubs.blank g) =
    (Reserve.addr w.afterHubs g,0,false) by simp [Reserve.title,Hubs.blank,Reserve.addr])

/-! An interval never alters any representative, even when a formerly dormant part becomes live. -/
theorem silent_leader (e : Delayed.Sheet V u.M)
    (h : w.Passed ρ old pins N u names B v₀ p₀) :
    w.afterHubs.leader v₀.M = w.afterHubs.leader u.M := by
  induction h with
  | init => rfl
  | gap _ _ ih => exact ih
  | @one i v t y k h a c b m z ih =>
    change w.afterHubs.leader t.M = _
    rcases b with ⟨_,rfl,_⟩|⟨_,l,j,s,x,g,_,_,rfl⟩
    · exact ih
    have r : ¬(u.M (w.afterHubs.ofAxis i)).live :=
      fun p => l (by rw [w.span_live h i p];exact p)
    funext g₀
    change w.afterHubs.leader (wake w.afterHubs v.M j s x) g₀ = _
    by_cases y : g₀ = w.afterHubs.ofAxis j
    · subst g₀
      rw [Hubs.leader,wake_here]
      change w.afterHubs.ofAxis j = _
      rw [w.same_child c g,e.alone _ (mt (e.touched _) r)]
    rw [Hubs.leader,wake_away y]
    exact congrFun ih _

/-! Compute the exact header of a silently woken old part from its saved passive axis and its earlier parent name. -/
section
variable {A' : Posted F (Fin n)} {M' : Table F w.peel.Tops (Fin n)}
  {raw : Reserve.Header} {d₁ : Reserve.Dir}

theorem silent_debut (f : Function.Injective ρ) (g : Ranked w.guide ρ)
    (m : w.Memorized ρ base old) (p : w.Indexed old pins) (e : w.HeadsAt ρ tips)
    (d : w.Passed ρ old pins N u names B v₀ p₀)
    (s : w.BeforeDead ρ N u) (c : w.Clear ρ Z₀ Q u N B)
    (a : w.peel.Tops) (l : v₀.M a ≠ u.M a) :
    ¬(u.M a).live ∧ w.DefaultTitle ρ B old pins p₀ tips v₀.L a (Reserve.title (v₀.M a)) := by
  let j := w.afterHubs.hub a
  have o : w.afterHubs.ofAxis j = a := w.afterHubs.own _
  have r := w.span_material f g m p d s j
  rw [o] at r
  obtain ⟨v,t,q,b,z⟩ := r.resolve_left l
  have h : ¬(u.M a).live := by
    intro y;apply l
    simpa only [o] using w.span_live d j (by rwa [o])
  obtain ⟨a₀,a₁⟩ := w.crossed_head f e d s c j (by rwa [o]) (by rwa [o])
  rw [o] at a₀ a₁ b
  have y : pins (Reserve.addr w.afterHubs a) = (v₀.M a).pin.val := by
    rw [Reserve.addr,a₁];exact v
  refine ⟨h,.inr ⟨a₀,by rwa [y],?_⟩⟩
  rw [latentTitle,y,Reserve.title,t,b,Reserve.addr]
  simp [Fin.ext_iff]

/-! Enlarging the set of published axes or resolving the next name does not invalidate the physical cells already stored. -/
theorem prior_extend (h : w.PriorName ρ N l) (e : N ≤ B) : w.PriorName ρ B l :=
  h.imp_right (by rintro ⟨j,a,q,r⟩;exact ⟨j,a,q.trans_le e,r⟩)

theorem described_extend (h : w.Described ρ N old pins names tips A g₀ hd₀ raw)
    (e : N ≤ B) (y : ∀ l, w.PriorName ρ N l → p₀ l = names l)
    (a : ∀ i, A.used i → A'.used i) :
    w.Described ρ B old pins p₀ tips A' g₀ hd₀ raw := by
  unfold Described at *
  by_cases z : raw.2.1 = 0 <;> simp only [z,↓reduceIte] at h ⊢
  · rcases h with r|⟨⟨i,b,m⟩,q,r⟩
    · exact .inl r
    refine .inr ⟨⟨i,b,a _ m⟩,w.prior_extend q e,?_⟩
    rw [r,latentTitle,latentTitle,y _ q]
  exact h

theorem file_extend (h : w.Filed ρ N old pins names tips A M d₀ k)
    (e : N ≤ B) (y : ∀ l, w.PriorName ρ N l → p₀ l = names l)
    (a : ∀ i, A.used i → A'.used i) :
    w.Filed ρ B old pins p₀ tips A' M d₀ k :=
  ⟨h.height,h.tree,fun g => w.described_extend (h.cells g) e y a⟩

theorem file_mark (h : w.Filed ρ (ρ i₁) old pins names tips A M d₀ k) (t : ℕ) :
    w.Filed ρ (ρ i₁+1) old pins (store names (i₁.val+2) t) tips A M d₀ k :=
  w.file_extend h (Nat.le_succ _) (fun _ q => w.prior_store q) (fun _ p => p)

/-! Retain the identical physical links and title array across the whole interval, regardless of the number of silent activations. -/
theorem silent_prior (d : w.Passed ρ old pins N u names B v₀ p₀)
    (r : w.PriorName ρ N l) : p₀ l = names l := by
  induction d with
  | init => rfl
  | gap _ _ ih => exact ih
  | one v _ _ _ _ _ ih => exact (w.prior_store (w.prior_extend r (w.span_le v))).trans ih

theorem file_cross (f : Function.Injective ρ) (g : Ranked w.guide ρ)
    (m : w.Memorized ρ base old) (p : w.Indexed old pins) (e : w.HeadsAt ρ tips)
    (d : w.Passed ρ old pins N u names B v₀ p₀)
    (s : w.BeforeDead ρ N u) (c : w.Clear ρ Z₀ Q u N B)
    (fr : Delayed.Sheet V u.M)
    (h : w.Filed ρ N old pins names tips u.L u.M d₀ k) :
    w.Filed ρ B old pins p₀ tips v₀.L v₀.M d₀ k := by
  have a := w.silent_leader fr d
  refine ⟨h.height,by rw [a];exact h.tree,fun j => ?_⟩
  rw [a]
  by_cases l : v₀.M j = u.M j
  · rw [l]
    exact w.described_extend (h.cells j) (w.span_le d) (fun _ q => w.silent_prior d q)
      (fun i q => (w.span_values f d i).1.mpr (.inr q))
  obtain ⟨y,r⟩ := w.silent_debut f g m p e d s c j l
  have b := fr.alone j (mt (fr.touched _) y)
  have z := h.cells j
  rw [b,Described] at z ⊢
  split
  · exact r
  next x =>
    rw [ite_eq_right x] at z
    rw [z] at x
    exact (y (Nat.pos_of_ne_zero x)).elim

/-! A directory view is a specification only. Each header lookup will be implemented against the file and the sparse raw overrides. -/
/-- A direct initial table or a table of references with a scalar owner lookup. -/
abbrev MemoRef := Bool × Mem ℕ × Mem ℕ × Mem ℕ × Mem ℕ

def directMemo (a : Mem ℕ) : MemoRef := (false,a,a,a,a)

def oldRead (a : MemoRef) (i : ℕ) :=
  if a.1 then
    let j := a.2.2.2.1 i
    if a.2.2.2.2 j = i then a.2.2.1 (a.2.1 j) else 0
  else a.2.1 i

theorem fixed_oldRead {p : X → MemoRef} {j : X → ℕ} (a : Fixed F p) (b : Fixed F j) :
    Fixed F (fun x => oldRead (p x) (j x)) :=
  by
    have k := a.snd.snd.snd.fst.get b
    have e := (a.snd.snd.snd.snd.get k).eq b
    have u := a.snd.snd.fst.get (a.snd.fst.get k)
    exact a.fst.branch (Fixed.by_test e u (.num 0)) (a.snd.fst.get b)

abbrev Keys := (MemoRef × Mem ℕ) × Mem ℕ × Mem ℕ

def hiddenTitle (s : Strip F) (a : Keys) (j : ℕ) : Reserve.Header :=
  let p := a.1.2 j
  (p,nameAt s a.2.2 (oldRead a.1.1 p),decide (p = j))

def presentTitle (s : Strip F) (a : Keys) (d : Reserve.Dir) (j : ℕ) :=
  if (d.2 j).2.1 = 0 then
    if isBegun s a.2.1 j then hiddenTitle s a j else (j,0,false)
  else d.2 j

def exposed (s : Strip F) (a : Keys) (d : Reserve.Dir) : Reserve.Dir :=
  (d.1,presentTitle s a d)

theorem hidden_exact {old : MemoRef} (h : w.Labeled ρ N u names extras)
    (e : w.Spliced J S G ρ B u) (r : w.PriorName ρ N (oldRead old (pins j₀))) (C : Mem (ℕ × F)) :
    hiddenTitle ((J,G),u.next,C) ((old,pins),tips,extras) j₀ =
      latentTitle (oldRead old) pins names j₀ := by
  simp only [hiddenTitle,latentTitle,w.label_read h e r C]

end

end NR53.Front.Look
