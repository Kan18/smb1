import Smb.Model.Game.Ext

/-!
# `ExtRel` reads only `extCells`

`extRel_congr`: two RAMs that agree on `extCells` give `ExtRel` the same value, for every `e`. The proof follows
`Sim/Leaf/OkCongr.lean`: every read `r c` is rewritten to `r' c` by the hypothesis at `c` (membership by
`decide`), after the slot lists are expanded; `kfScan` by induction on its fuel. So the proof also checks the list
against the definitions: a read outside `extCells` would leave an `r` that the final step cannot close.
-/
namespace Smb.Model.Game
open Smb.Model.Play

theorem kfScan_congr {r r' : Ram} (hE9 : r 0xE9 = r' 0xE9) (hEA : r 0xEA = r' 0xEA) (h6CC : r 0x6CC = r' 0x6CC)
    (h76A : r 0x76A = r' 0x76A) (h71B : r 0x71B = r' 0x71B) (h71D : r 0x71D = r' 0x71D) :
    ∀ n i page, kfScan r n i page = kfScan r' n i page := by
  have hs : scrRight r = scrRight r' := by simp only [scrRight, h71B, h71D]
  intro n
  induction n with
  | zero => intro i page; rfl
  | succ n ih =>
    intro i page
    rw [kfScan, kfScan]
    simp only [hE9, hEA, h6CC, h76A, ih]
    rw [hs]

theorem extRel_congr {r r' : Ram} {e : Ext} (h : ∀ a ∈ extCells, r a = r' a) : ExtRel r e ↔ ExtRel r' e := by
  have e00F : r 0x00F = r' 0x00F := h _ (by decide)
  have e010 : r 0x010 = r' 0x010 := h _ (by decide)
  have e011 : r 0x011 = r' 0x011 := h _ (by decide)
  have e012 : r 0x012 = r' 0x012 := h _ (by decide)
  have e013 : r 0x013 = r' 0x013 := h _ (by decide)
  have e014 : r 0x014 = r' 0x014 := h _ (by decide)
  have e016 : r 0x016 = r' 0x016 := h _ (by decide)
  have e017 : r 0x017 = r' 0x017 := h _ (by decide)
  have e018 : r 0x018 = r' 0x018 := h _ (by decide)
  have e019 : r 0x019 = r' 0x019 := h _ (by decide)
  have e01A : r 0x01A = r' 0x01A := h _ (by decide)
  have e01B : r 0x01B = r' 0x01B := h _ (by decide)
  have e01E : r 0x01E = r' 0x01E := h _ (by decide)
  have e01F : r 0x01F = r' 0x01F := h _ (by decide)
  have e020 : r 0x020 = r' 0x020 := h _ (by decide)
  have e021 : r 0x021 = r' 0x021 := h _ (by decide)
  have e022 : r 0x022 = r' 0x022 := h _ (by decide)
  have e023 : r 0x023 = r' 0x023 := h _ (by decide)
  have e026 : r 0x026 = r' 0x026 := h _ (by decide)
  have e027 : r 0x027 = r' 0x027 := h _ (by decide)
  have e039 : r 0x039 = r' 0x039 := h _ (by decide)
  have e058 : r 0x058 = r' 0x058 := h _ (by decide)
  have e059 : r 0x059 = r' 0x059 := h _ (by decide)
  have e05A : r 0x05A = r' 0x05A := h _ (by decide)
  have e05B : r 0x05B = r' 0x05B := h _ (by decide)
  have e05C : r 0x05C = r' 0x05C := h _ (by decide)
  have e06E : r 0x06E = r' 0x06E := h _ (by decide)
  have e06F : r 0x06F = r' 0x06F := h _ (by decide)
  have e070 : r 0x070 = r' 0x070 := h _ (by decide)
  have e071 : r 0x071 = r' 0x071 := h _ (by decide)
  have e072 : r 0x072 = r' 0x072 := h _ (by decide)
  have e073 : r 0x073 = r' 0x073 := h _ (by decide)
  have e087 : r 0x087 = r' 0x087 := h _ (by decide)
  have e088 : r 0x088 = r' 0x088 := h _ (by decide)
  have e089 : r 0x089 = r' 0x089 := h _ (by decide)
  have e08A : r 0x08A = r' 0x08A := h _ (by decide)
  have e08B : r 0x08B = r' 0x08B := h _ (by decide)
  have e08C : r 0x08C = r' 0x08C := h _ (by decide)
  have e0CF : r 0x0CF = r' 0x0CF := h _ (by decide)
  have e0D0 : r 0x0D0 = r' 0x0D0 := h _ (by decide)
  have e0D1 : r 0x0D1 = r' 0x0D1 := h _ (by decide)
  have e0D2 : r 0x0D2 = r' 0x0D2 := h _ (by decide)
  have e0D3 : r 0x0D3 = r' 0x0D3 := h _ (by decide)
  have e0D4 : r 0x0D4 = r' 0x0D4 := h _ (by decide)
  have e0E9 : r 0x0E9 = r' 0x0E9 := h _ (by decide)
  have e0EA : r 0x0EA = r' 0x0EA := h _ (by decide)
  have e3E4 : r 0x3E4 = r' 0x3E4 := h _ (by decide)
  have e3E5 : r 0x3E5 = r' 0x3E5 := h _ (by decide)
  have e3E6 : r 0x3E6 = r' 0x3E6 := h _ (by decide)
  have e3E7 : r 0x3E7 = r' 0x3E7 := h _ (by decide)
  have e3E8 : r 0x3E8 = r' 0x3E8 := h _ (by decide)
  have e3E9 : r 0x3E9 = r' 0x3E9 := h _ (by decide)
  have e3EC : r 0x3EC = r' 0x3EC := h _ (by decide)
  have e3ED : r 0x3ED = r' 0x3ED := h _ (by decide)
  have e401 : r 0x401 = r' 0x401 := h _ (by decide)
  have e402 : r 0x402 = r' 0x402 := h _ (by decide)
  have e403 : r 0x403 = r' 0x403 := h _ (by decide)
  have e404 : r 0x404 = r' 0x404 := h _ (by decide)
  have e405 : r 0x405 = r' 0x405 := h _ (by decide)
  have e6CC : r 0x6CC = r' 0x6CC := h _ (by decide)
  have e71B : r 0x71B = r' 0x71B := h _ (by decide)
  have e71D : r 0x71D = r' 0x71D := h _ (by decide)
  have e746 : r 0x746 = r' 0x746 := h _ (by decide)
  have e76A : r 0x76A = r' 0x76A := h _ (by decide)
  have e770 : r 0x770 = r' 0x770 := h _ (by decide)
  have e772 : r 0x772 = r' 0x772 := h _ (by decide)
  have e796 : r 0x796 = r' 0x796 := h _ (by decide)
  have e797 : r 0x797 = r' 0x797 := h _ (by decide)
  have e798 : r 0x798 = r' 0x798 := h _ (by decide)
  have e799 : r 0x799 = r' 0x799 := h _ (by decide)
  have e79A : r 0x79A = r' 0x79A := h _ (by decide)
  have e79B : r 0x79B = r' 0x79B := h _ (by decide)
  have kf : KoopaFree r ↔ KoopaFree r' := by
    unfold KoopaFree; rw [kfScan_congr e0E9 e0EA e6CC e76A e71B e71D]
  obtain ⟨front, pu, sf, blocks⟩ := e
  unfold ExtRel
  cases front <;> cases pu <;>
    simp only [playPhase, FrontRel, PURel, starFlagOf, blocksOf, blockOf, slots5, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true, evCap, hp, kf, List.findSome?_cons,
      List.findSome?_nil, UInt16.reduceAdd, e00F, e010, e011, e012, e013, e014, e016, e017, e018, e019, e01A, e01B, e01E, e01F, e020,
      e021, e022, e023, e026, e027, e039, e058, e059, e05A, e05B, e05C, e06E, e06F, e070, e071, e072, e073, e087,
      e088, e089, e08A, e08B, e08C, e0CF, e0D0, e0D1, e0D2, e0D3, e0D4, e0E9, e0EA, e3E4, e3E5, e3E6, e3E7, e3E8,
      e3E9, e3EC, e3ED, e401, e402, e403, e404, e405, e6CC, e71B, e71D, e746, e76A, e770, e772, e796, e797, e798,
      e799, e79A, e79B]

end Smb.Model.Game
