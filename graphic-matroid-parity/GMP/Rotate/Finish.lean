import GMP.Rotate.Equations

/-! # Accounting for a whole numerical change, from active to active -/

namespace GMP.Epoch

open GMP.Search GMP.Search.Ordered.Input UMP.HI
open GMP.Panels GMP.Cost GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Shell.Meta GMP.Panels.FrozenChart GMP.Near.Fixed
open GMP.Direct
open GMP.Hues.Private (Desk)
open GMP.Tour.History (Data)
open GMP.Near.Engine (Batch)
open GMP.Panels.FrozenChart.Printer (resultAt wordAt)

variable {n m k c d j C₁ C₂ C₃ : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {W V X Y : Type} {ask : Shelf.Get W}
  {F : Thick.Device W Data} {B : h.Bag} {u : Front (Row n m)}
  {cap : ℕ} {g : Row n m → Bool} {roll : Press.Roll W} {ids : Array ℕ}
  {p : Page F} {e : Space F}
  {α : Duo (Space F)} {st : α.Active} {x₁ x₂ : Batch 4} {o : Stock α x₁ x₂}
  {b : Place h F ask c cap} {l l' : Sheet h F}
  {Z : Commit.Positions (Row n m)} {Y₀ : (B.view true).Day Z}
  {rate fund : ℕ} {lk : Link b α x₁ x₂ rate}
  {req : Near.Tier.Request} {box : Desk} {x : Direct.Stamp.Store}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts Press.send Tracks.commit
  Dated.prepare

noncomputable def renewal (α : Duo (Space F)) (x₁ x₂ : Batch 4) (n k cap : ℕ) :=
  workCost n k cap + prepCost F n k cap + refresh α x₁ x₂ + Duo.activationCost + 11

private theorem total_renew {a b c d e f g h i j k m r : ℕ}
    (old : a+b ≤ c+3) (page : d+e ≤ f+g+h+6)
    (next : i+j ≤ b+k+m) :
    a+(d+i+1)+1 + (e+j+r) ≤ h+c+r + (f+g+k+m+11) := by omega

attribute [local irreducible] Duo.freeze Duo.activate successor

theorem Stock.Hot.finish (hot :
    o.Hot (snap h u g (b.page l)) (menus l x₁ x₂) (lk.values l g) st)
    (ok : b.Good B l) (new : b.Good (B.next Y₀) l')
    (arrive : l'.route = l.route.arrive B.days Z (B.next Y₀))
    (lo : ((B.next Y₀).view true).initial.Refines u) (step : Changed b l l' roll ids) :
    let v := α.finish (α.carry st roll,ids)
    pending (B.next Y₀) l' o lk u v.1 ∧
      v.2 + balance l' o lk (history cap l') u v.1 ≤
        balance l o lk (history cap l) u st + renewal α x₁ x₂ n k cap := by
  have held := hot.update (changes (Front.Refines.refl u)) (hot.view.write roll).mem
  obtain ⟨fixed,iced,endFee⟩ := held.freeze
  obtain ⟨fresh,same,paid⟩ := step.update hot.view
  have dawn := iced.update (changes (Front.Refines.refl u)) fresh.mem
  have first := ok.advance new arrive x₁
  have second := ok.advance new arrive x₂
  have phase := lk.opens (V:=menus l x₁ x₂) (u:=u) (g:=u.keep) new first second
  obtain ⟨ext,now,cost⟩ := dawn.openDay phase
  have live : Guard (B.next Y₀) u.keep := fun _ a => (B.next Y₀).kept_at lo a
  rw [α.finish_eq (α.carry st roll) ids fixed]
  dsimp only [Duo.carry]
  rw [number_eq fresh]
  refine ⟨⟨lo,u.keep,live,now⟩,?_⟩
  have bank := congrArg (fun e : Space F => e.2.1.1) ext
  rw [now.charged,hot.charged,bank,same]
  exact total_renew (r:=Direct.bank u st.2.2.1.1) endFee paid cost

end GMP.Epoch
