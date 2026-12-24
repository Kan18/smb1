import Smb.Sim.Writer.StatusCode

/-!
# `RunGameTimer` (`jsr` at `$AF35`, `$B74F`-`$B799`) and `DigitsMathRoutine` (`$8F5F`-`$8F96`): code facts

Generated from the ROM. The bytes are checked against `romB` by `native_decide`.
-/
namespace Smb.Sim.Reader
open Smb Smb.Abs Smb.Plan Smb.Hardware Smb.Mach Smb.Sim Smb.Sim.Reader

/-- Code bytes `$AF35`-`$AF37`, `$B74F`-`$B799`, `$8F5F`-`$8F96` in a ROM image `prg` (indexed like `Plain.prg`). -/
def TC (prg : Ram) : Prop :=
  prg 0x2F35 = 0x20 ∧ prg 0x2F36 = 0x4F ∧ prg 0x2F37 = 0xB7 ∧ prg 0x374F = 0xAD ∧ prg 0x3750 = 0x70 ∧ prg 0x3751 = 0x07 ∧ prg 0x3752 = 0xF0 ∧ prg 0x3753 = 0x4F ∧ prg 0x3754 = 0xA5 ∧ prg 0x3755 = 0x0E ∧ prg 0x3756 = 0xC9 ∧ prg 0x3757 = 0x08 ∧ prg 0x3758 = 0x90 ∧ prg 0x3759 = 0x49 ∧ prg 0x375A = 0xC9 ∧ prg 0x375B = 0x0B ∧ prg 0x375C = 0xF0 ∧ prg 0x375D = 0x45 ∧ prg 0x375E = 0xA5 ∧ prg 0x375F = 0xB5 ∧ prg 0x3760 = 0xC9 ∧ prg 0x3761 = 0x02 ∧ prg 0x3762 = 0xB0 ∧ prg 0x3763 = 0x3F ∧ prg 0x3764 = 0xAD ∧ prg 0x3765 = 0x87 ∧ prg 0x3766 = 0x07 ∧ prg 0x3767 = 0xD0 ∧ prg 0x3768 = 0x3A ∧ prg 0x3769 = 0xAD ∧ prg 0x376A = 0xF8 ∧ prg 0x376B = 0x07 ∧ prg 0x376C = 0x0D ∧ prg 0x376D = 0xF9 ∧ prg 0x376E = 0x07 ∧ prg 0x376F = 0x0D ∧ prg 0x3770 = 0xFA ∧ prg 0x3771 = 0x07 ∧ prg 0x3772 = 0xF0 ∧ prg 0x3773 = 0x26 ∧ prg 0x3774 = 0xAC ∧ prg 0x3775 = 0xF8 ∧ prg 0x3776 = 0x07 ∧ prg 0x3777 = 0x88 ∧ prg 0x3778 = 0xD0 ∧ prg 0x3779 = 0x0C ∧ prg 0x377A = 0xAD ∧ prg 0x377B = 0xF9 ∧ prg 0x377C = 0x07 ∧ prg 0x377D = 0x0D ∧ prg 0x377E = 0xFA ∧ prg 0x377F = 0x07 ∧ prg 0x3780 = 0xD0 ∧ prg 0x3781 = 0x04 ∧ prg 0x3782 = 0xA9 ∧ prg 0x3783 = 0x40 ∧ prg 0x3784 = 0x85 ∧ prg 0x3785 = 0xFC ∧ prg 0x3786 = 0xA9 ∧ prg 0x3787 = 0x18 ∧ prg 0x3788 = 0x8D ∧ prg 0x3789 = 0x87 ∧ prg 0x378A = 0x07 ∧ prg 0x378B = 0xA0 ∧ prg 0x378C = 0x23 ∧ prg 0x378D = 0xA9 ∧ prg 0x378E = 0xFF ∧ prg 0x378F = 0x8D ∧ prg 0x3790 = 0x39 ∧ prg 0x3791 = 0x01 ∧ prg 0x3792 = 0x20 ∧ prg 0x3793 = 0x5F ∧ prg 0x3794 = 0x8F ∧ prg 0x3795 = 0xA9 ∧ prg 0x3796 = 0xA4 ∧ prg 0x3797 = 0x4C ∧ prg 0x3798 = 0x06 ∧ prg 0x3799 = 0x8F ∧ prg 0x0F5F = 0xAD ∧ prg 0x0F60 = 0x70 ∧ prg 0x0F61 = 0x07 ∧ prg 0x0F62 = 0xC9 ∧ prg 0x0F63 = 0x00 ∧ prg 0x0F64 = 0xF0 ∧ prg 0x0F65 = 0x16 ∧ prg 0x0F66 = 0xA2 ∧ prg 0x0F67 = 0x05 ∧ prg 0x0F68 = 0xBD ∧ prg 0x0F69 = 0x34 ∧ prg 0x0F6A = 0x01 ∧ prg 0x0F6B = 0x18 ∧ prg 0x0F6C = 0x79 ∧ prg 0x0F6D = 0xD7 ∧ prg 0x0F6E = 0x07 ∧ prg 0x0F6F = 0x30 ∧ prg 0x0F70 = 0x16 ∧ prg 0x0F71 = 0xC9 ∧ prg 0x0F72 = 0x0A ∧ prg 0x0F73 = 0xB0 ∧ prg 0x0F74 = 0x19 ∧ prg 0x0F75 = 0x99 ∧ prg 0x0F76 = 0xD7 ∧ prg 0x0F77 = 0x07 ∧ prg 0x0F78 = 0x88 ∧ prg 0x0F79 = 0xCA ∧ prg 0x0F7A = 0x10 ∧ prg 0x0F7B = 0xEC ∧ prg 0x0F7C = 0xA9 ∧ prg 0x0F7D = 0x00 ∧ prg 0x0F7E = 0xA2 ∧ prg 0x0F7F = 0x06 ∧ prg 0x0F80 = 0x9D ∧ prg 0x0F81 = 0x33 ∧ prg 0x0F82 = 0x01 ∧ prg 0x0F83 = 0xCA ∧ prg 0x0F84 = 0x10 ∧ prg 0x0F85 = 0xFA ∧ prg 0x0F86 = 0x60 ∧ prg 0x0F87 = 0xDE ∧ prg 0x0F88 = 0x33 ∧ prg 0x0F89 = 0x01 ∧ prg 0x0F8A = 0xA9 ∧ prg 0x0F8B = 0x09 ∧ prg 0x0F8C = 0xD0 ∧ prg 0x0F8D = 0xE7 ∧ prg 0x0F8E = 0x38 ∧ prg 0x0F8F = 0xE9 ∧ prg 0x0F90 = 0x0A ∧ prg 0x0F91 = 0xFE ∧ prg 0x0F92 = 0x33 ∧ prg 0x0F93 = 0x01 ∧ prg 0x0F94 = 0x4C ∧ prg 0x0F95 = 0x75 ∧ prg 0x0F96 = 0x8F

def TCBytes : List (UInt16 × UInt8) := [(0xAF35, 0x20), (0xAF36, 0x4F), (0xAF37, 0xB7), (0xB74F, 0xAD), (0xB750, 0x70), (0xB751, 0x07), (0xB752, 0xF0), (0xB753, 0x4F), (0xB754, 0xA5), (0xB755, 0x0E), (0xB756, 0xC9), (0xB757, 0x08), (0xB758, 0x90), (0xB759, 0x49), (0xB75A, 0xC9), (0xB75B, 0x0B), (0xB75C, 0xF0), (0xB75D, 0x45), (0xB75E, 0xA5), (0xB75F, 0xB5), (0xB760, 0xC9), (0xB761, 0x02), (0xB762, 0xB0), (0xB763, 0x3F), (0xB764, 0xAD), (0xB765, 0x87), (0xB766, 0x07), (0xB767, 0xD0), (0xB768, 0x3A), (0xB769, 0xAD), (0xB76A, 0xF8), (0xB76B, 0x07), (0xB76C, 0x0D), (0xB76D, 0xF9), (0xB76E, 0x07), (0xB76F, 0x0D), (0xB770, 0xFA), (0xB771, 0x07), (0xB772, 0xF0), (0xB773, 0x26), (0xB774, 0xAC), (0xB775, 0xF8), (0xB776, 0x07), (0xB777, 0x88), (0xB778, 0xD0), (0xB779, 0x0C), (0xB77A, 0xAD), (0xB77B, 0xF9), (0xB77C, 0x07), (0xB77D, 0x0D), (0xB77E, 0xFA), (0xB77F, 0x07), (0xB780, 0xD0), (0xB781, 0x04), (0xB782, 0xA9), (0xB783, 0x40), (0xB784, 0x85), (0xB785, 0xFC), (0xB786, 0xA9), (0xB787, 0x18), (0xB788, 0x8D), (0xB789, 0x87), (0xB78A, 0x07), (0xB78B, 0xA0), (0xB78C, 0x23), (0xB78D, 0xA9), (0xB78E, 0xFF), (0xB78F, 0x8D), (0xB790, 0x39), (0xB791, 0x01), (0xB792, 0x20), (0xB793, 0x5F), (0xB794, 0x8F), (0xB795, 0xA9), (0xB796, 0xA4), (0xB797, 0x4C), (0xB798, 0x06), (0xB799, 0x8F), (0x8F5F, 0xAD), (0x8F60, 0x70), (0x8F61, 0x07), (0x8F62, 0xC9), (0x8F63, 0x00), (0x8F64, 0xF0), (0x8F65, 0x16), (0x8F66, 0xA2), (0x8F67, 0x05), (0x8F68, 0xBD), (0x8F69, 0x34), (0x8F6A, 0x01), (0x8F6B, 0x18), (0x8F6C, 0x79), (0x8F6D, 0xD7), (0x8F6E, 0x07), (0x8F6F, 0x30), (0x8F70, 0x16), (0x8F71, 0xC9), (0x8F72, 0x0A), (0x8F73, 0xB0), (0x8F74, 0x19), (0x8F75, 0x99), (0x8F76, 0xD7), (0x8F77, 0x07), (0x8F78, 0x88), (0x8F79, 0xCA), (0x8F7A, 0x10), (0x8F7B, 0xEC), (0x8F7C, 0xA9), (0x8F7D, 0x00), (0x8F7E, 0xA2), (0x8F7F, 0x06), (0x8F80, 0x9D), (0x8F81, 0x33), (0x8F82, 0x01), (0x8F83, 0xCA), (0x8F84, 0x10), (0x8F85, 0xFA), (0x8F86, 0x60), (0x8F87, 0xDE), (0x8F88, 0x33), (0x8F89, 0x01), (0x8F8A, 0xA9), (0x8F8B, 0x09), (0x8F8C, 0xD0), (0x8F8D, 0xE7), (0x8F8E, 0x38), (0x8F8F, 0xE9), (0x8F90, 0x0A), (0x8F91, 0xFE), (0x8F92, 0x33), (0x8F93, 0x01), (0x8F94, 0x4C), (0x8F95, 0x75), (0x8F96, 0x8F)]

theorem romB_TC : TCBytes.all (fun q => romB q.1 == q.2) = true := by native_decide

theorem TC_of_code {prg : Ram} (h : ∀ a : UInt16, 0x8000 ≤ a → prg (a &&& 0x7FFF) = romB a) : TC prg := by
  have hb := romB_TC
  simp only [TCBytes, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, r41, r42, r43, r44, r45, r46, r47, r48, r49, r50, r51, r52, r53, r54, r55, r56, r57, r58, r59, r60, r61, r62, r63, r64, r65, r66, r67, r68, r69, r70, r71, r72, r73, r74, r75, r76, r77, r78, r79, r80, r81, r82, r83, r84, r85, r86, r87, r88, r89, r90, r91, r92, r93, r94, r95, r96, r97, r98, r99, r100, r101, r102, r103, r104, r105, r106, r107, r108, r109, r110, r111, r112, r113, r114, r115, r116, r117, r118, r119, r120, r121, r122, r123, r124, r125, r126, r127, r128, r129, r130, r131, r132, r133⟩ := hb
  exact ⟨(h 0xAF35 (by decide)).trans r0,
    (h 0xAF36 (by decide)).trans r1,
    (h 0xAF37 (by decide)).trans r2,
    (h 0xB74F (by decide)).trans r3,
    (h 0xB750 (by decide)).trans r4,
    (h 0xB751 (by decide)).trans r5,
    (h 0xB752 (by decide)).trans r6,
    (h 0xB753 (by decide)).trans r7,
    (h 0xB754 (by decide)).trans r8,
    (h 0xB755 (by decide)).trans r9,
    (h 0xB756 (by decide)).trans r10,
    (h 0xB757 (by decide)).trans r11,
    (h 0xB758 (by decide)).trans r12,
    (h 0xB759 (by decide)).trans r13,
    (h 0xB75A (by decide)).trans r14,
    (h 0xB75B (by decide)).trans r15,
    (h 0xB75C (by decide)).trans r16,
    (h 0xB75D (by decide)).trans r17,
    (h 0xB75E (by decide)).trans r18,
    (h 0xB75F (by decide)).trans r19,
    (h 0xB760 (by decide)).trans r20,
    (h 0xB761 (by decide)).trans r21,
    (h 0xB762 (by decide)).trans r22,
    (h 0xB763 (by decide)).trans r23,
    (h 0xB764 (by decide)).trans r24,
    (h 0xB765 (by decide)).trans r25,
    (h 0xB766 (by decide)).trans r26,
    (h 0xB767 (by decide)).trans r27,
    (h 0xB768 (by decide)).trans r28,
    (h 0xB769 (by decide)).trans r29,
    (h 0xB76A (by decide)).trans r30,
    (h 0xB76B (by decide)).trans r31,
    (h 0xB76C (by decide)).trans r32,
    (h 0xB76D (by decide)).trans r33,
    (h 0xB76E (by decide)).trans r34,
    (h 0xB76F (by decide)).trans r35,
    (h 0xB770 (by decide)).trans r36,
    (h 0xB771 (by decide)).trans r37,
    (h 0xB772 (by decide)).trans r38,
    (h 0xB773 (by decide)).trans r39,
    (h 0xB774 (by decide)).trans r40,
    (h 0xB775 (by decide)).trans r41,
    (h 0xB776 (by decide)).trans r42,
    (h 0xB777 (by decide)).trans r43,
    (h 0xB778 (by decide)).trans r44,
    (h 0xB779 (by decide)).trans r45,
    (h 0xB77A (by decide)).trans r46,
    (h 0xB77B (by decide)).trans r47,
    (h 0xB77C (by decide)).trans r48,
    (h 0xB77D (by decide)).trans r49,
    (h 0xB77E (by decide)).trans r50,
    (h 0xB77F (by decide)).trans r51,
    (h 0xB780 (by decide)).trans r52,
    (h 0xB781 (by decide)).trans r53,
    (h 0xB782 (by decide)).trans r54,
    (h 0xB783 (by decide)).trans r55,
    (h 0xB784 (by decide)).trans r56,
    (h 0xB785 (by decide)).trans r57,
    (h 0xB786 (by decide)).trans r58,
    (h 0xB787 (by decide)).trans r59,
    (h 0xB788 (by decide)).trans r60,
    (h 0xB789 (by decide)).trans r61,
    (h 0xB78A (by decide)).trans r62,
    (h 0xB78B (by decide)).trans r63,
    (h 0xB78C (by decide)).trans r64,
    (h 0xB78D (by decide)).trans r65,
    (h 0xB78E (by decide)).trans r66,
    (h 0xB78F (by decide)).trans r67,
    (h 0xB790 (by decide)).trans r68,
    (h 0xB791 (by decide)).trans r69,
    (h 0xB792 (by decide)).trans r70,
    (h 0xB793 (by decide)).trans r71,
    (h 0xB794 (by decide)).trans r72,
    (h 0xB795 (by decide)).trans r73,
    (h 0xB796 (by decide)).trans r74,
    (h 0xB797 (by decide)).trans r75,
    (h 0xB798 (by decide)).trans r76,
    (h 0xB799 (by decide)).trans r77,
    (h 0x8F5F (by decide)).trans r78,
    (h 0x8F60 (by decide)).trans r79,
    (h 0x8F61 (by decide)).trans r80,
    (h 0x8F62 (by decide)).trans r81,
    (h 0x8F63 (by decide)).trans r82,
    (h 0x8F64 (by decide)).trans r83,
    (h 0x8F65 (by decide)).trans r84,
    (h 0x8F66 (by decide)).trans r85,
    (h 0x8F67 (by decide)).trans r86,
    (h 0x8F68 (by decide)).trans r87,
    (h 0x8F69 (by decide)).trans r88,
    (h 0x8F6A (by decide)).trans r89,
    (h 0x8F6B (by decide)).trans r90,
    (h 0x8F6C (by decide)).trans r91,
    (h 0x8F6D (by decide)).trans r92,
    (h 0x8F6E (by decide)).trans r93,
    (h 0x8F6F (by decide)).trans r94,
    (h 0x8F70 (by decide)).trans r95,
    (h 0x8F71 (by decide)).trans r96,
    (h 0x8F72 (by decide)).trans r97,
    (h 0x8F73 (by decide)).trans r98,
    (h 0x8F74 (by decide)).trans r99,
    (h 0x8F75 (by decide)).trans r100,
    (h 0x8F76 (by decide)).trans r101,
    (h 0x8F77 (by decide)).trans r102,
    (h 0x8F78 (by decide)).trans r103,
    (h 0x8F79 (by decide)).trans r104,
    (h 0x8F7A (by decide)).trans r105,
    (h 0x8F7B (by decide)).trans r106,
    (h 0x8F7C (by decide)).trans r107,
    (h 0x8F7D (by decide)).trans r108,
    (h 0x8F7E (by decide)).trans r109,
    (h 0x8F7F (by decide)).trans r110,
    (h 0x8F80 (by decide)).trans r111,
    (h 0x8F81 (by decide)).trans r112,
    (h 0x8F82 (by decide)).trans r113,
    (h 0x8F83 (by decide)).trans r114,
    (h 0x8F84 (by decide)).trans r115,
    (h 0x8F85 (by decide)).trans r116,
    (h 0x8F86 (by decide)).trans r117,
    (h 0x8F87 (by decide)).trans r118,
    (h 0x8F88 (by decide)).trans r119,
    (h 0x8F89 (by decide)).trans r120,
    (h 0x8F8A (by decide)).trans r121,
    (h 0x8F8B (by decide)).trans r122,
    (h 0x8F8C (by decide)).trans r123,
    (h 0x8F8D (by decide)).trans r124,
    (h 0x8F8E (by decide)).trans r125,
    (h 0x8F8F (by decide)).trans r126,
    (h 0x8F90 (by decide)).trans r127,
    (h 0x8F91 (by decide)).trans r128,
    (h 0x8F92 (by decide)).trans r129,
    (h 0x8F93 (by decide)).trans r130,
    (h 0x8F94 (by decide)).trans r131,
    (h 0x8F95 (by decide)).trans r132,
    (h 0x8F96 (by decide)).trans r133⟩

set_option hygiene false in
macro "tc" : tactic => `(tactic| (simp only [TC] at hc; obtain ⟨gAF35, gAF36, gAF37, gB74F, gB750, gB751, gB752, gB753, gB754, gB755, gB756, gB757, gB758, gB759, gB75A, gB75B, gB75C, gB75D, gB75E, gB75F, gB760, gB761, gB762, gB763, gB764, gB765, gB766, gB767, gB768, gB769, gB76A, gB76B, gB76C, gB76D, gB76E, gB76F, gB770, gB771, gB772, gB773, gB774, gB775, gB776, gB777, gB778, gB779, gB77A, gB77B, gB77C, gB77D, gB77E, gB77F, gB780, gB781, gB782, gB783, gB784, gB785, gB786, gB787, gB788, gB789, gB78A, gB78B, gB78C, gB78D, gB78E, gB78F, gB790, gB791, gB792, gB793, gB794, gB795, gB796, gB797, gB798, gB799, g8F5F, g8F60, g8F61, g8F62, g8F63, g8F64, g8F65, g8F66, g8F67, g8F68, g8F69, g8F6A, g8F6B, g8F6C, g8F6D, g8F6E, g8F6F, g8F70, g8F71, g8F72, g8F73, g8F74, g8F75, g8F76, g8F77, g8F78, g8F79, g8F7A, g8F7B, g8F7C, g8F7D, g8F7E, g8F7F, g8F80, g8F81, g8F82, g8F83, g8F84, g8F85, g8F86, g8F87, g8F88, g8F89, g8F8A, g8F8B, g8F8C, g8F8D, g8F8E, g8F8F, g8F90, g8F91, g8F92, g8F93, g8F94, g8F95, g8F96⟩ := hc))

/-- The PCs of the piece: the `jsr`, `RunGameTimer` up to its `jmp`, `DigitsMathRoutine`. -/
def inGT (a : UInt16) : Bool := a == 0xAF35 || (0xB74F ≤ a && a ≤ 0xB799) || (0x8F5F ≤ a && a ≤ 0x8F96)

/-- `DigitsMathRoutine`'s PCs (shared by the timer and the flag's score). -/
def inDM (a : UInt16) : Bool := 0x8F5F ≤ a && a ≤ 0x8F96

/-- A run inside a smaller domain is a run inside a larger one. -/
theorem nrun_mono {prg : Ram} {D E : UInt16 → Bool} (hDE : ∀ a, D a = true → E a = true) :
    ∀ (n : Nat) (r : Regs) (ram : Ram) (res : Regs × Ram), nrun prg D n r ram = some res →
      nrun prg E n r ram = some res
  | 0, r, ram, res, h => by simpa [nrun] using h
  | n + 1, r, ram, res, h => by
    simp only [nrun] at h ⊢
    by_cases hD : D r.pc = true
    · rw [if_pos hD] at h; rw [if_pos (hDE _ hD)]
      cases e : nxt prg r ram with
      | none => rw [e] at h; simp at h
      | some q =>
        obtain ⟨r1, ram1⟩ := q
        rw [e] at h; exact nrun_mono hDE n _ _ res h
    · rw [if_neg hD] at h; simp at h

theorem inDM_GT (a : UInt16) (h : inDM a = true) : inGT a = true := by
  simp only [inDM, inGT] at h ⊢; simp [h]

end Smb.Sim.Reader
