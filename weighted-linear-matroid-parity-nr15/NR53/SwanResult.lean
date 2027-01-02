import NR53.PintailReserve
import NR53.SkylarkProgram
import NR53.SkylarkChange
import NR53.SkylarkRead

/-! The updated filing, log and edit list come from one run. Elapsed time is the quantity already stored in the shift source. -/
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
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Reserve.Strand
variable {tips : Mem ℕ} {roots src : Ids} {i' : Fin n}
variable {S₁ : Mem ℕ} {p₉ : ℕ → ℕ × ℕ} {k₉ a₉ : ℕ}
variable {h : Opening c tips roots}
variable {a₀ : TagTable} {g₉ : Log.Book} {ν : Fin n → ℕ}
  {S₀ S₂ labels ps ps' entries : Mem ℕ}
variable {a₁ a₂ : Filing} {f₀ : Reserve.Shelf}
  {d₁ : Drawer F}
open Phys.Uncut Phys.Reader.Collect Reserve.Borders
variable {ζ : Pocket F} {raw : Mem (Pile F)} {z₀ : Layers} {bs : Borders.Lines}
  {order₉ : Bins} {r₆ : Filled F} {read : Peek F}
  {D₆ M₉ A₉ B₉ L₉ C₉ K₉ : ℕ} {x₀ : Cabinet F}
variable {clock₀ : PriceClock} {r₈ : PinnedOut F} {E₉ : ℕ}

abbrev TimedIn (F : Type) := PinnedIn F × PriceClock
abbrev TimedOut (F : Type) := PinnedOut F × PriceClock

def getPriceJob (z : TimedIn F × PinnedOut F) : QuoteJob :=
  (((z.1.1.1.1.2.2.1,z.1.1.1.2.1.1.2.1.1.2),(z.2.1.1.2.1.1,z.2.1.1.1.1.1.1.1.2.1)),z.1.2,z.1.1.1.2.1.1.2.1.2.2.2.2,z.2.1.1.2.2.1.1)

def offerPrice (F : Type) : Code F (TimedIn F × PinnedOut F) QuoteJob :=
  (.pair (.pair (.pair (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .snd (.seq .snd .fst))))))
        (.seq .fst (.seq .fst (.seq .fst (.seq .snd (.seq .fst (.seq .fst (.seq .snd (.seq .fst (.seq .fst .snd))))))))))
      (.pair (.seq .snd (.seq .fst (.seq .fst (.seq .snd (.seq .fst .fst)))))
        (.seq .snd (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .snd .fst)))))))))))
    (.pair (.seq .fst .snd)
      (.pair (.seq .fst (.seq .fst (.seq .fst (.seq .snd (.seq .fst (.seq .fst (.seq .snd (.seq .fst (.seq .snd (.seq .snd (.seq .snd .snd)))))))))))
        (.seq .snd (.seq .fst (.seq .fst (.seq .snd (.seq .snd (.seq .fst .fst)))))))))

def timePass (p : Code F (PinnedIn F) (PinnedOut F)) (v : Code F QuoteJob PriceClock) :
    Code F (TimedIn F) (TimedOut F) :=
  (.pair .id (.seq .fst p) : Code F (TimedIn F) _).seq (.pair .snd ((offerPrice F).seq v))

theorem timePass_run (p : Code F (PinnedIn F) (PinnedOut F)) (v : Code F QuoteJob PriceClock)
    (z : TimedIn F) :
    let a := p.run z.1
    let b := v.run (getPriceJob (z,a.1))
    (timePass p v).run z = ((a.1,b.1),a.2+b.2) := by
  simp only [timePass,offerPrice,getPriceJob,Code.run,zero_add]

def newIndex (r : PinnedOut F) : PriceIndex :=
  (r.1.1.2.1.1,r.1.1.1.1.1.1.1.2.1)

theorem getPriceJob_eq (c : w.ScanEnv) (p : PriceClock) (u : PinnedOut F)
    (a : TagTable) (m : Mem ℕ) (bs : Borders.Lines) (z₀ : Layers)
    (raw : Mem (Pile F)) (B : Bins) (tips : Mem ℕ) (roots : Ids) :
    getPriceJob (((c.prePages tips roots raw z₀ bs B,a,m),p),u) =
      (((z₀.1,c.tree),newIndex u),p,elapsed x,u.1.1.2.2.1.1) := rfl

/-! The cost of processing the edit list can use the same two potentials as the filing update. -/
section

include y in
theorem PinnedFund.edits (h : PinnedFund c y d₀ C M₉ K A₉ B₉ C₉ K₉ g s τ)
    (b : roots.1 ≤ w.openingRoots.card) (p : Denotes x n ζ) (o : Ordered n x)
    (f : Held.Frame F) (r : k ≤ E₉ * (areaCost w+y.relabeled.card+c.surcharge roots)) :
    PinnedFund c y d₀ C (M₉+E₉) (K+E₉) (A₉+E₉) B₉ C₉ K₉ g s (τ+k) := by
  obtain ⟨T,u,v,t⟩ := h
  refine ⟨T,u,v,?_⟩
  have a := Nat.mul_le_mul_left E₉ (drop_reserve y p o f)
  have d := Nat.mul_le_mul_left E₉ (surcharge_plus (c:=c) y b)
  unfold occupied eventRoom groupRoom RoomFor at t ⊢
  linarith only [r,a,d,t]

end

/-! Price and membership updates are verified together on the same execution and the same axes. -/
section

def TimedResult (h : Opening c tips roots)
    (y : Look w.peel.hubs (hopBack x) w.peel.parts)
    (C M K A B D E : ℕ) (z : TimedOut F × ℕ) :=
  Pinned h y C M K A B D E (z.1.1,z.2) ∧
    Quoted (hopBack x) n (newIndex z.1.1) z.1.2

set_option maxHeartbeats 1750000 in
include y in
theorem Pinned.advance (d : Pinned h y C M₉ K A₉ B₉ C₉ K₉ (r₈,τ))
    (b : roots.1 ≤ w.openingRoots.card) (g : Regime w z₀)
    (r : logFactor n ≤ c.β) (v : Denotes x n ζ) (o : Ordered n x) (f : Held.Frame F)
    (t₀ : Quoted x n (z₀.1,c.tree) clock₀)
    {prog : Code F QuoteJob PriceClock}
    (q : ∀ z, (prog.run z).1 = stepPrice z ∧ (prog.run z).2 ≤ E₉*(z.2.2.2.1+1))
    (raw : Mem (Pile F)) (bs : Borders.Lines) (B : Bins) (a : TagTable) (m : Mem ℕ) :
    let z := prog.run (getPriceJob (((c.prePages tips roots raw z₀ bs B,a,m),clock₀),r₈))
    TimedResult h y C (M₉+E₉) (K+E₉) (A₉+E₉) B₉ C₉ K₉ ((r₈,z.1),τ+z.2) := by
  obtain ⟨v₀,T,t₁,e₀,j₀,m₀,l₀,p,G,U,P₀,Y,H₀,J₀,R₀,D₀,Q₀,O₀,S₀⟩ := d
  dsimp only
  rw [getPriceJob_eq]
  obtain ⟨e,l⟩ := q (((z₀.1,c.tree),newIndex r₈),clock₀,elapsed x,r₈.1.1.2.2.1.1)
  rw [e]
  have b₁ := G.edits y b v o f (l.trans (Nat.mul_le_mul_left E₉ (p.edits_price y r h.list b Y)))
  refine ⟨⟨v₀,T,t₁,e₀,j₀,m₀,l₀,p,b₁,U,P₀,Y,H₀,J₀,R₀,D₀,Q₀,O₀,S₀⟩,?_⟩
  obtain ⟨_,u,_⟩ := G
  have h₁ : CountsFor w (z₀.1,c.tree) := ⟨g.1.toFiled,access_log c.file⟩
  have h₂ : CountsFor y (newIndex r₈) := ⟨U.1.toFiled,access_log u⟩
  exact p.quoted y r h.list h₁ h₂ Y t₀

end

/-! Sparse parent, roster, membership, rate, and price maintenance in a single deterministic program. -/
set_option maxHeartbeats 2700000 in
theorem sparse_timed (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (TimedIn F) (TimedOut F)) (C M K A B D₁ E : ℕ), 0 < C ∧
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {c : w.ScanEnv} {tips : Mem ℕ} {roots : Ids} {raw : Mem (Pile F)}
      {x₀ : Cabinet F} {D₆ : ℕ} {bs : Borders.Lines} {z : Layers} {ζ : Pocket F} {order₉ : Bins}
      {a : TagTable} {u : Mem ℕ} {clock : PriceClock}
      (h : Opening c tips roots) (b : roots.1 ≤ w.openingRoots.card)
      (r : InOrder w x₀ D₆ (c.sourceKit raw z bs)) (g : Regime w z)
      (α : Companions n z.1.1 order₉),
      c.chart = litData (hopBack x).1.1 → logFactor n ≤ c.β →
      n ≤ 2^c.height → c.tree.1.2+4*n ≤ OrderTree.limit c.height →
      Denotes x n ζ → Held.Frame F → Tagged w a → Aligned w a c.old c.pins u →
      Quoted x n (z.1,c.tree) clock →
      ∀ y : Look w.peel.hubs (hopBack x) w.peel.parts,
      let h' := h.pageStep b r g α
      TimedResult (h'.withDir (in_release h' b r.headers g.1 g.2)) y C M K A B D₁ E
        (p.run ((c.prePages tips roots raw z bs order₉,a,u),clock)) := by
  obtain ⟨p,C,M,K,A,B,D₁,E,pos,t⟩ := sparse_pinned F
  obtain ⟨q,L,e⟩ := price_program F
  refine ⟨timePass p q,C,M+L,K+L,A+L,B,D₁,E,pos,?_⟩
  intro n U H _ D R x P w c tips roots raw x₀ D₆ bs z ζ order₉ a u clock h b r g α hx l n₀ m₀ v f t₀ a₁ a₂ y
  have d := t h b r g α hx l n₀ m₀ v f t₀ a₁ y
  dsimp only
  rw [timePass_run]
  exact d.advance y b g l v r.now f a₂ e raw bs order₉ a u

end NR53.Front.Look.ScanEnv
