import NR53.SilentEditMerge
import NR53.SilentEditPull
import NR53.SpliceDeskSuffix
import NR53.SilentReadCross

/-! Contraction touches one header besides the already charged union operations on the collected group identifiers. -/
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
variable {A' : Posted F (Fin n)} {M' : Table F w.peel.Tops (Fin n)}
  {raw : Reserve.Header} {d₁ : Reserve.Dir}
variable {p : Tablet F}
variable {pool : Keys} {z₀ : Fin n → F} {link : Union.Links} {targets : Fin n → Prop}
variable {ids : Ids}

def fuseDir (a : Front.Data F) (s : Strip F) (b : Keys) (d : Reserve.Dir) (k j : ℕ)
    (ids : Ids) :=
  sealHeader s b d (Union.many d.1 k (a.2.1 j) (Reserve.hubs a ids))
    (keyAt a (exposed s b d) k j)

theorem file_fuse (h : w.Filed ρ N old pins names tips A M d₀ k)
    (r : Tracks w.afterHubs (exposed s₀ pool d₀) M k) (a : InputOK w.afterHubs a₀)
    (fr : Delayed.Sheet V M) (m : Reserve.Mates w.afterData A' i₁ ids)
    (l : (M (w.afterHubs.ofAxis j₁)).live)
    (t : Hubs.hit M (w.afterHubs.collect M A' i₁) (w.afterHubs.ofAxis j₁)) :
    w.Filed ρ N old pins names tips A
      (Hubs.merge M (w.afterHubs.ofAxis j₁) (w.afterHubs.collect M A' i₁))
      (fuseDir a₀ s₀ pool d₀ k j₁.val ids) k := by
  have b := (r.weld_ok a fr m l t).tree
  rw [fuseDir,r.name a]
  exact w.file_join h r fr l t b

/-! Match the exact deterministic winner and trigger computed from the two sparse header sweeps. -/
section
variable {pane : Reserve.Pane F} {bit : Bool}

def consolidate (a : Front.Data F) (s : Strip F) (b : Keys) (d : Reserve.Dir) (k : ℕ)
    (y : Stick F) (ids : Ids) :=
  let v := exposed s b d
  if Reserve.promote a v k y ids then fuseDir a s b d k (Reserve.winner a v k ids) ids else d

theorem file_settle (h : w.Filed ρ N old pins names tips A M d₀ k)
    (r : Tracks w.afterHubs (exposed s₀ pool d₀) M k) (a : InputOK w.afterHubs a₀)
    (fr : Delayed.Sheet V M) (m : Reserve.Mates w.afterData A' i₁ ids)
    (l : ∀ g, Hubs.hit M (w.afterHubs.collect M A' i₁) g → (M g).live)
    (y : m₀.2.1 = (w.afterHubs.label M i₁).val)
    (e : m₀.2.2 ≠ 0 ↔ (M (w.afterHubs.ofAxis i₁)).entry i₁ ≠ 0) :
    ∃ g, w.afterHubs.Keeps M A' i₁ g ∧
      Tracks w.afterHubs (Reserve.settle a₀ (exposed s₀ pool d₀) k m₀ ids)
        (Delayed.finish w.afterHubs M A' i₁ g) k ∧
      w.Filed ρ N old pins names tips A (Delayed.finish w.afterHubs M A' i₁ g)
        (consolidate a₀ s₀ pool d₀ k m₀ ids) k := by
  obtain ⟨j,b,v⟩ := r.choice a fr m l
  have q : Reserve.promote a₀ (exposed s₀ pool d₀) k m₀ ids = true ↔
      Delayed.trigger w.afterHubs M A' i₁ := by
    simp only [Reserve.promote,Bool.or_eq_true,y,r.multiple_ok a m,Bool.not_eq_true',
      decide_eq_false_iff_not,e,Delayed.trigger]
  refine ⟨_,v,?_⟩
  simp only [consolidate,Reserve.settle,Delayed.finish,q,b]
  split
  · exact ⟨r.weld_ok a fr m (l _ v.1) v.1,w.file_fuse h r a fr m (l _ v.1) v.1⟩
  · exact ⟨r,h⟩

/-! A covered corrected ray supplies the contraction list used by the same commit. -/
theorem file_corrected (h : w.Filed ρ N old pins names tips u.L u.M d₀ k)
    (r : Tracks w.afterHubs (exposed s₀ pool d₀) u.M k)
    (c : Reserve.Current w.afterHubs pane u.L u.order)
    (fr : Delayed.Frame V u.M u.L u.order) (q : w.afterHubs.permits u.M i₁)
    (s : ¬Pressure w.afterData w.afterHubs u.M u.L u.order i₁) (l : ¬u.L.used i₁)
    (f : Fresh u.L u.order u.next)
    (e : Reserve.stamp pane j = (u.M (w.afterHubs.ofAxis i₁)).time)
    (b : Reserve.Covers w.afterData Q u.L i₁ (w.afterHubs.ray u.M i₁)) :
    let z := Reserve.adjust pane i₁.val j (w.afterHubs.label u.M i₁).val
    let G := u.L.add i₁ (w.afterHubs.ray u.M i₁)
    ∃ g, w.afterHubs.Keeps u.M G i₁ g ∧
      Tracks w.afterHubs (Reserve.settle pane.1 (exposed s₀ pool d₀) k z
        (Reserve.neighbors pane Q z i₁.val)) (Delayed.finish w.afterHubs u.M G i₁ g) k ∧
      w.Filed ρ N old pins names tips u.L (Delayed.finish w.afterHubs u.M G i₁ g)
        (consolidate pane.1 s₀ pool d₀ k z (Reserve.neighbors pane Q z i₁.val)) k := by
  have y := V.source _ (fr.issue q s)
  have m := c.mates (c.corrected fr q e) b y l
  exact w.file_settle h r c.data fr.toSheet m (fun _ v => (fr.partner q s l f v).1)
    rfl (c.nonzero fr q e)

/-! Append the output to the mixed position, update one correction, and account for the rebalancing potential. -/
def insertion (p : Tablet F) (i : ℕ) (b : Bool) : Log.Insert :=
  (p.1.1,p.1.2.1,i,b)

def publishAt (p : Tablet F) (i : ℕ) (b : Bool) (y : Stick F) (d : Reserve.Dir) (note : ℕ) : Tablet F :=
  (((p.1.1.1,Log.placeAt (insertion p i b)),p.1.2.1+1,store p.1.2.2 i y.2),p.2.1,d,pushId note p.2.2.2)

theorem house_write (h : w.Houses ρ N B names u S k p) (l : ¬u.L.used i₁)
    (r : i₁ ∉ w.unpassed ρ B) (m : p.1.1.2.1.2 < OrderTree.limit p.1.1.1)
    (q : w.afterHubs.permits u.M i₁) (z : ¬Pressure w.afterData w.afterHubs u.M u.L u.order i₁)
    (t : w.afterHubs.Keeps u.M (u.L.add i₁ (w.afterHubs.ray u.M i₁)) i₁ g₀)
    (a : m₀.1 = i₁.val) (v : Reserve.denotes m₀ (w.afterHubs.ray u.M i₁))
    (d : w.Filed ρ N (oldRead p.2.1.1.1) p.2.1.1.2 names p.2.1.2.1 u.L (u.addAt w.afterHubs i₁ g₀).M d₀ k) (note : ℕ) :
    ∃ T, w.Houses ρ N B names (u.addAt w.afterHubs i₁ g₀) T k
        (publishAt p i₁.val (w.dye i₁) m₀ d₀ note) ∧
      Log.placeCost (insertion p i₁.val (w.dye i₁)) + prepay p.1.1.1 T ≤
        2*perInsert p.1.1.1 + prepay p.1.1.1 S := by
  obtain ⟨T,e,y⟩ := w.splice_append h.mixed l r m g₀
  have b : Delayed.Move w.afterHubs Set.univ w.fixedOld u (u.addAt w.afterHubs i₁ g₀) :=
    .issue (Set.mem_univ _) q l z t
  refine ⟨T,⟨?_,?_,slip_add h.slips a v l,h.heads,w.label_chain h.labels (.step .nil b),
    w.file_extend d le_rfl (fun _ _ => rfl) (fun _ g => Or.inr g)⟩,?_⟩
  · exact congrArg (·+1) h.frontier
  · simp only [publishAt,insertion,h.frontier]
    exact e
  · rw [insertion,h.frontier]
    exact y

/-! The actual selected group and new posting are legal, with the same file insertion fee that is used to meter the program. -/
def contactsAt (a : Front.Data F) (p : Tablet F) (Q : Reserve.Index) (k i : ℕ) :=
  let z := asOffice a p
  Reserve.neighbors z.1.1 Q (Reserve.corrected z k i) i

def noteAt (a : Front.Data F) (p : Tablet F) (Q : Reserve.Index) (k i : ℕ) :=
  Reserve.keyAt a p.2.2.1 k (Reserve.winner a (asOffice a p).2 k (contactsAt a p Q k i))

def postAt (a : Front.Data F) (p : Tablet F) (Q : Reserve.Index) (k i : ℕ) (b : Bool) :=
  let z := asOffice a p
  let y := Reserve.corrected z k i
  let d := consolidate a p.1 p.2.1 p.2.2.1 k y (contactsAt a p Q k i)
  publishAt p i b y d (noteAt a p Q k i)

theorem house_commit (h : w.Houses ρ N B names u S k p)
    (a : InputOK w.afterHubs a₀) (fr : Delayed.Frame V u.M u.L u.order)
    (q : w.afterHubs.permits u.M i₁)
    (z : ¬Pressure w.afterData w.afterHubs u.M u.L u.order i₁)
    (l : ¬u.L.used i₁) (f : Fresh u.L u.order u.next)
    (b : Reserve.Covers w.afterData Q u.L i₁ (w.afterHubs.ray u.M i₁))
    (r : i₁ ∉ w.unpassed ρ B) (m : p.1.1.2.1.2 < OrderTree.limit p.1.1.1) :
    ∃ g T, w.afterHubs.Keeps u.M (u.L.add i₁ (w.afterHubs.ray u.M i₁)) i₁ g ∧
      Implements w.afterHubs (Reserve.commit (asOffice a₀ p) Q k i₁.val) k
        (u.addAt w.afterHubs i₁ g) ∧
      w.Houses ρ N B names (u.addAt w.afterHubs i₁ g) T k
        (postAt a₀ p Q k i₁.val (w.dye i₁)) ∧
      Log.placeCost (insertion p i₁.val (w.dye i₁)) + prepay p.1.1.1 T ≤
        2*perInsert p.1.1.1 + prepay p.1.1.1 S := by
  have t := w.as_office fr h a
  have e := t.writes.parent_key fr q
  obtain ⟨g,v,r₀,d⟩ := w.file_corrected h.directory t.links t.writes.toCurrent fr q z l f e b
  obtain ⟨T,h',y⟩ := w.house_write h l r m q z v rfl (t.writes.corrected fr q e) d
    (noteAt a₀ p Q k i₁.val)
  refine ⟨g,T,v,?_,?_,y⟩
  · simp only [Reserve.commit,Reserve.corrected,Reserve.boss,t.card_eq]
    exact ⟨t.writes.append (a:=i₁) rfl (t.writes.corrected fr q e) l f,r₀⟩
  simp only [postAt,contactsAt,Reserve.corrected,Reserve.boss,t.card_eq]
  exact h'

end

end NR53.Front.Look
