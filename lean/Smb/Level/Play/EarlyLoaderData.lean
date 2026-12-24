/-!
# `tools/sum/early-loader.cfg`, as a string

Made by `tools/sum/embed.sh early-loader Play EarlyLoader earlyLoaderHints`.
-/
namespace Smb.Level.Play

def earlyLoaderHints : String := "entry AF8F F9
cell 340 0
cell 725 0 1 2 3 4 5 6 7 8 9 A B
exit AF92
nes
fast
forkabs b04a e
pnox 8212
pnox b04a
pnox 81c6
pnox 85f1
order 1
gwiden 10
widen c71b c7a8
p 24 25 26 27 64 65 66 67 a4 a5 a6 a7 e4 e5 e6 e7
splita 8e04 8e18
splity 8e04 8e18
splitcr 4 8e04 8e18
splita e15b e161
psplity e3f0
psplita e1b5
splita e418 e41a
splitcr 2 e41a e41e
splity e41b e41e
splitab e41d e41e 23 24
guard e41f e431 3 23
guard e388 e3ac 3 23
guard dfc1 e00b 3 23
guard e1b5 e1c5 3 23
splitcb 6 9be1 9bf5 d0
splitcb 6 e3f0 e431 d0
splitcb 6 e388 e3ac d0
splitcb 6 dfc1 e00b d0
splitcb 6 e1b5 e1c5 d0
splitcr 0 85f0 8622
splity 8600 8622
splita 8f11 8f1c
splity 8f1c 8f3a
splitcr 3 8f11 8f5e
splita b76c b772
splitcr 7 90d4 90e6
splity 90d4 90e1
splity 89ef 89f9
splity 92b0 92c8
splity c886 c88f
track 300
pnox ebaa
psplity ebaa
splitcr 8 af01 af0f
splitcr 8 c047 c047
splitcr e9 c0c0 c2a0
track 0 8
track eb ef
track 16 1b
track f 14
track 1e 23
track e7 ea
track 739 73b
track 110 115
track 6e 73
track 87 8c
track cf d4
track b6 bb
track 6e5 6ea
track 74e
forkx c047 f
forkrelz c047 f 0
forkx c26c 16
psplitx c26c 16
forkx c905 16
psplitx c905 16
splitcr 73b c0c0 c2a0
splitcr 73a c0c0 c2a0
splitcr 739 c0c0 c2a0
splity c0c0 c2a0
splity ea4b ea57
forkxnz c047 16 f
forkx e87d 16
splita 8F11 8F1C
splita B79A B79D
splita B9CF B9D6
splita BEE0 BEE2
splitab B5E8 B617 29 80 d8
splitab DC93 DC96 cf
splitab DCBC DCBF 10 20
splitab DCFA DCFC cf
splitab DD6B DD71 20 e4
splitab DD8A DD90 8 d0
splitab DDA4 DDA6 24 26 6d 8a c6
splitab DF9D DFA0 24 26 6d 8a c6
splitcb 57 B5E8 B617 29 80 d8
splitcb ce DC91 DCC4 10 20 cf
splitcr 0 89E1 8A40
splitcr 0 DD5E DD9B
splitcr 0 DF9A DFBE
splitcr 704 DC98 DCC4
splitcr 714 DC98 DCC4
splitcr 754 DC98 DCC4
splitcr 8 863F 8642
splitcr 8 8A61 8B07
splity 89EF 89F9
splity BDF6 BE01
splity DCAB DCC4
splity DFB0 DFB8
track ce
track 57
track 704
track 714
track 754
track eb
track 24 33
track 3e4 3f0
forkrel 81c6 1
track 6e0 6f2
splitcr 6e0 81c6 8222
splity 81c6 8222
splita 81c6 8222
splitcr 28 81c6 8222
track 770
track 772
track 7c7
splity f6e2 f6f3
splita f6ed f6f3
splitcr 7c7 f6df f6e7
reads 8182 6fc 770 772 776-777 340
reads 81c6 0 6e0-700 74e 340
reads 8212 0-fb fd-fe 109 10d-14b 1a9 1ff-235 2a9 2fa-312 340 363-36a 387-44b 450 456 46a-4c6 6a0-6d7 6d9-6de 6e4-778 77a 77f-787 789-7c0 7d6-7ee 7f8-7fa 7fc-7fd 340
reads 8220 4a0 340
reads 8223 340
reads 830e 340
reads 8325 77a 340
reads 836b 717-718 340
reads 83a0 0-41 45-ef 109 132-14b 1a9 200-22d 2a9 2fa-312 340 363-364 368-36a 398 3a1 3a9 3ac-42d 432-44a 450 456 46a 47d 484 490-4c5 6a0-6b8 6bc 6cf 6d6 6e4-6fd 6ff-706 708-70b 70e 712 714 716 719-74e 752-757 759-778 77a 782-785 789-7ad 7b1 7d6-7ee 340
reads 84c3 0 2-3 8 15-35 10f-14b 2fa-312 3ee 6e4-703 753 75a 770 7d6-7ee 340
reads 85f1 0 300 744 74e 753 756 340
reads 8808 753 75a 75c 75f 770 77a 340 300-33f 341-362
reads 88a5 73c 340
reads 896a 0-1 340 3f8-410 720-721 340 341-362
reads 89e1 0 9 300 6d4 74e 340
reads 8a4d 0-6 74e 340
reads 8a61 0-6 300 3eb-403 340
reads 8a6b 0-6 300 340
reads 8a6d 0-6 300 340
reads 8a8f 340
reads 8a97 0-6 340
reads 8acd 0 4-5 340
reads 8e19 778 340
reads 8e2d 340
reads 8e5c 0 749-761 340
reads 8e6a 0 749-761 340
reads 8eed 340
reads 8f06 0 2-3 300 7d6-7ee 340
reads 8f11 2-3 300 7d6-7ee 340
reads 8f5f 132-14b 770 7d6-7ee 340
reads 8f97 7d6-7f4 340
reads 8f9e 7d6-7f4 340
reads 90cc 6-7 340
reads 90ed 710 743 74e 752 770 340
reads 9248 753 757 759-778 77a 340
reads 9282 753 759-778 77a 340
reads 92aa 340
reads 92af 340
reads 92b0 0-8 e-2d ce-e8 340 3f8-410 46a 6a0-6b8 71f-721 723 725-74e 753 75a 75c-75d 75f-760 770 77a 7a9 340
reads 92c8 0-8 e-2d ce-e8 340 3f8-410 46a 6a0-6b8 71f-721 723 725-74e 753 75a 75c-75d 75f-760 770 77a 7a9 340 341-362
reads 9508 0 5-8 e-2d ce-e8 46a 6a0-6b8 723 725-726 728-74e 753 75a 75c-75d 75f-760 770 77a 7a9 340
reads 9589 72c 340
reads 9595 0 5-8 e-2d ce-e8 46a 6a0-6b8 723 725-726 728 72a 72c-74e 753 75a 75c-75d 75f-760 770 77a 7a9 340
reads 9716 0 15-2d 340
reads 98b3 5-6 6a0-6b8 72f-747 340
reads 9939 e7-e8 72c-747 340
reads 994a e-26 340
reads 9b36 0 340
reads 9b7d 6a0-6b8 735 340
reads 9bac e7-e8 72c-747 340
reads 9baf 72f-747 340
reads 9bbb e7-e8 72c-744 340
reads 9bcb 726 340
reads 9bd3 7 340
reads 9be1 340
reads 9c03 75f-760 340
reads 9c09 340
reads 9c13 75f-760 340
reads 9c22 e7-e8 74e-750 340
reads aeea 0-fb fd-fe 109 10d-14b 1a9 1ff-235 2a9 2fa-312 340 363-368 36a 387-44b 450 456 46a-4c6 6a0-6d7 6d9-6de 6e4-716 719-74e 752-778 77a 77f 781-787 789-7c0 7d6-7ee 7f8-7fa 340
reads af6f 0-8 e-2d ce-e8 340 3f8-410 46a 6a0-6b8 71f-721 723 725-74e 753 75a 75c-75d 75f-760 770 773 77a 7a9 340
reads af93 0 4-7 c 6c-9d 3a1 6ff 719-733 73d 755 778 785 340
reads afc4 0 4-7 c 6c-9d 719-733 73d 778 340
reads b038 71a 71c 340
reads b04a 0-e 15-41 45 56-fb 132-14b 1a9 2a9 2fa-312 398-399 3a1 3a9 3ac-3cf 3e9-44a 450 456 47d 490 498-4b0 6bc 6d6 6de 6fc 6ff-706 708-70b 70e 710 712-716 719-733 73d 743-744 746-748 74e 752-778 77a 782-785 789 79d 7b1 7d6-7ee 340
reads b0e6 0-8 a-e 15-41 45 56-ee 132-14b 1a9 2a9 2fa-312 398 3a1 3a9 3ac-3cf 3e9-42d 432-44a 450 456 47d 490 498-4b0 6bc 6d6 6fc 6ff-706 708-70b 70e 712 714 716 719-733 73d 743 747-748 74e 752-757 759-75a 75d-75e 770 774 778 782-785 789 79d 7b1 7d6-7ee 340
reads b1dd 774 340
reads b200 ce 340
reads b213 774 340
reads b21f 0-8 a-e 15-41 45 56-ee 132-14b 1a9 2a9 2fa-312 398 3a1 3a9 3ac-3cf 3e9-42d 432-44a 450 456 47d 490 498-4b0 6bc 6d6 6fc 6ff-706 708-70b 70e 712 714 716 719-733 73d 743 747-748 74e 752-757 759-75a 75d-75e 770 774 778 782-785 789 79d 7b1 7d6-7ee 340
reads b273 340
reads b288 0 3c4 340
reads b29a 3c4 340
reads b329 0-2 7 a-e 1d 33 45 56-e5 3ff-42d 432-44a 450 456 47d 490 6fc 700-706 708-70b 70e 747 74e 754 782-783 789 340
reads b450 0 a-e 1d 33 45 9f b5 ce 47d 490 700-704 70e 74e 754 782-783 340
reads b58f 33 45 6fc 700 340
reads b5cc 57 450 456 490 701-702 705 340
reads b624 0-a d-51 56-fb 3ac-3cf 3d2-3d3 3d7-3ef 3ff-44a 483 498-4c5 6ce 6eb-708 70c 714 719-733 74e 756 75f 792 7a7-7bf 340
reads b689 0-9 e-51 56-ec 3ac-3cf 3d2 3d7-3ef 3ff-42d 432-44a 483 498-4c5 6eb-708 719-733 74e 75f 340
reads b6f9 7 33 6d 86 ce e3-fb 42b-443 792 7a7-7bf 340
reads b70b 7 33 6d 86 ce e3-fb 42b-443 340
reads b74f 0 2-3 8 e b5 132-14b 300 744 74e 753 756 759 770 787 7d6-7ee 7f8-7fa 340
reads b7b8 0-2 7 9 6d 86 9e-e5 415-42d 432-44a 46a-48e 490 747 74e 340
reads b855 0-8 e 15-2d 6c-9d b4-e6 10d-10f 132-14b 2fa-312 3ae 3d1 416-42e 6e4-6fc 70f 719-733 753 770 7d6-7ee 340
reads b91e 75-a6 d6-ee 398 340
reads b9bc 0-9 e-35 39 45-e6 eb-ed ef 109 200-22d 300 363 36a 3ac-3ef 3ff-42d 432-44a 46a-4c5 6cc 6e4-6fc 70e 719-733 744 747 74e 753 756 75f 76a 789-7bf 340
reads ba33 0-9 e 15-35 39 45-e6 eb-ed ef 109 200-22d 300 363 36a 3ac-3ef 3ff-42d 432-44a 484 490-4c5 6e4-6fc 70e 719-733 744 747 74e 753 756 75f 76a 789-7ad 340
reads ba94 8 e-26 29-41 7a8 340
reads bac3 0-2 4-9 1d-41 45-e6 300 3ac-3cf 3d6 3ff-42d 432-44a 498-4c5 6ad-6d5 6f2-70a 719-733 744 747 74e 753 756 79e-79f 340
reads bb51 0 2-3 6 8 29-41 132-14b 2fa-312 3e9-401 748 753 75a 75e 770 7d6-7ee 340
reads bb84 29-41 340
reads bb96 0-2 4-9 1d-41 45-f2 300 3ac-3cf 3d6 3ff-42d 432-44a 498-4c5 6ad-6d5 6f2-70a 719-733 744 747 74e 753 756 775 79e-79f 340
reads bbfe 0 2-3 8 132-14b 2fa-312 753 75a 75e 770 7d6-7ee 340
reads bc27 0 2-3 8 132-14b 2fa-312 753 770 7d6-7ee 340
reads bc30 0 2-3 8 2fa-312 753 7d6-7ee 340
reads bc36 0 2-3 8 2fa-312 7d6-7ee 340
reads bced 0-8 25-41 6d 75-a6 b5 ce d6-ee 132-14b 2a9 2fa-312 398 3a9 3e9-401 6bc 714 748 74e 753-754 756 75a 75e 770 79d 7d6-7ee 340
reads bd84 6d 86 b5 340
reads bd9b 0-8 29-41 75-a6 d6-ee 132-14b 2a9 2fa-312 398 3a9 3e9-401 748 74e 753 756 75a 75e 770 7d6-7ee 340
reads bdf6 340
reads be02 0-8 29-41 75-a6 d6-ee 132-14b 2fa-312 3e9-401 748 74e 753 75a 75e 770 7d6-7ee 340
reads be1f 0-8 29-41 132-14b 2fa-312 3e9-401 748 74e 753 75a 75e 770 7d6-7ee 340
reads be41 75-a6 d6-ee 340
reads be70 0-9 e 25-3d 56-f0 202-21e 3b1-3b2 3bc-3bd 3d4 3e7-42d 432-44a 6eb-703 719-733 74e 340
reads bed4 0-7 300-301 3e3-403 340
reads bf02 0-2 8 56-9d 3ff-417 340
reads bf09 0-2 56-9d 3ff-417 70e 340
reads bf0f 0-2 56-9d 3ff-417 340
reads bf63 0-2 7-8 1d-35 9e-e5 415-42d 432-44a 340
reads bf6b 0-2 7-8 9e-e5 415-42d 432-44a 340
reads bf88 0-2 7-8 9e-e5 415-42d 432-44a 340
reads bf8c 0-2 7-8 9e-e5 415-42d 432-44a 340
reads bf92 0-2 7-8 9e-e5 415-42d 432-44a 340
reads bf96 0-2 7-8 9e-e5 415-42d 432-44a 340
reads bfa4 0-2 7 9e-e5 415-42d 432-44a 340
reads bfad 0-2 7 9e-e5 415-42d 432-44a 340
reads bfb4 0-2 7-8 15-2d 9e-e5 1a9 415-42d 432-44a 340
reads bfb7 0-2 7-8 15-2d 9e-e5 415-42d 432-44a 340
reads bfd7 0-2 7 9e-e5 415-42d 432-44a 340
reads c047 0-ef fd-fe 109 124-14b 1a9 1ff-22d 2fa-312 363-368 36a 387-3ef 3ff-42e 432-44b 484 490-4c6 6cb-6cd 6cf 6d1 6d3 6d6-6d7 6d9-6dd 6e4-6fc 70e 714 719-733 739-73b 743-747 74e 753-754 756 75f 76a 770 775 786 789-7c0 7d6-7ee 7f8-7fa 340
reads c08c 6d 71a-71b 725 72a 340
reads c226 0-35 39 45-b7 ce-ee fd-fe 367-368 398 3a0 6cb-6cc 6d1 6d3 6d7 6dd 71b 71d 739 74e 756 75f 76a 775 78f 7a6-7c0 340
reads c26c 0-35 39 45-b7 ce-ee fd-fe 367-368 398 3a0 6cb-6cc 6d1 6d3 6d7 6dd 71b 71d 739 74e 756 75f 76a 775 78f 7a6-7c0 340
reads c2f7 ce-e6 340
reads c30e 76a 340
reads c33d 340
reads c346 ce-e6 340
reads c363 340
reads c38a 340
reads c575 e-26 6d-9e ce-e6 340
reads c5d8 71b 71d 340
reads c787 ce-e6 340
reads c84b 6d-9e 340
reads c857 6d-9e 340
reads c871 6d-9e 340
reads c8d7 0-9 15-35 45-9d 9f-e6 eb-ed ef 109 200-22d 363 36a 3ae 3c4-3dc 6e4-6fc 70e 719-733 747 75f 789-7ad 340
reads c905 0-e6 3a1-3b9 3d1 3ff-42e 432-44b 6cc 747 76a 775 789-7c0 340
reads c982 0-2 4-9 e 15-35 45-e6 1a9 300 3a1-3b9 3ff-42e 432-44b 6cc 719-733 747 340
reads c998 340
reads ca77 0-2 7-9 15-35 56-e5 3ff-42d 432-44a 76a 795-7ad 340
reads caf9 0-2 7-8 56-e5 3ff-42d 432-44a 340
reads cb45 1 9 57-6f 9f-b7 340
reads cb47 1 9 57-6f 9f-b7 340
reads cb66 0-2 8 56-9d 9f-b7 3ff-417 340
reads cbdf 9 9f-b7 ce-e6 433-44b 795-7ad 340
reads cd3c 0-9 15-2d 33-4b 57-9d 9f-e5 ed ef 207 300 387-39f 3ae 3b9 3d1 6cf 6e4-6fc 714 719-733 744 747 74e 753-754 756 79e-79f 340
reads cdbb 0-9 b5 ce 207 300 3ae 3b9 714 744 747 74e 753-754 756 79e-79f 340
reads ce08 0 4-9 b5 ce 207 300 714 744 747 74e 753-754 756 79e-79f 340
reads ce8e 0-2 340
reads cf6c 0-2d 57-b7 775 340
reads d071 8 340
reads d1bc 0-9 e 15-35 39 45-e6 eb-ed ef 109 200-22d 300 363 36a 3ac-3ef 484 490-4c5 6e4-6fc 70e 719-733 744 747 74e 753 756 75f 76a 789-7ad 340
reads d1d9 367 340
reads d1eb 0-1 4-9 1d-35 6c-9e b4-e6 3ae 3b9 3d1 400-42e 433-44b 6cc 6e4-6fc 719-733 747 340
reads d365 0 8 85-9d cd-e5 3ae 3b9 6e4-6fc 71c 340
reads d410 7 33-4b 57-6f 9f-b7 340
reads d541 0-2 6d-9e ce-e6 300 6cc 340
reads d5b1 340
reads d614 0 e 6d 86 b5-e6 340
reads d655 e 9f-e6 3a1-3b9 416-42e 433-44b 747 340
reads d65b 9f-b7 ce-e6 416-42e 433-44b 747 340
reads d67a 0-3 15-35 6d-9e 71a-71d 340
reads d6d9 0-1 6-9 e-3b 6d-9e cd-e6 3ae 3d7-3ef 483 4ab-4c5 71c 74e 75f 340
reads d73e 0-1 8 e-35 6d-9e cd-e6 3ae 483 71c 74e 75f 340
reads d795 15-35 6d-9e ce-e6 3ae 74e 340
reads d7c4 0 6-9 63-7b 300 3d6 4ab-4c5 6bd-6d5 744 747 74e 753 756 79e-79f 340
reads d853 0 6-9 e 15-35 39 45-9f b5 ce-e6 300 3ad-3ae 3d0-3d1 3d7-3ef 484 490-4a8 4ab-4c5 744 74e 753 756 76a 791 795-7ad 340
reads d92c 0 8 300 744 74e 753 756 79e 340
reads d931 0 8 300 744 74e 753 756 340
reads d948 8 340
reads da05 6d-9e 340
reads da11 ce-e6 3ae 340
reads da33 1 6-9 e-35 45-9e ce-e6 124-13c 3ae 3d1 3d7-3ef 490-4a8 4ab-4c5 74e 340
reads dab4 1 8 15-35 45-9e ce-e6 124-13c 3ae 74e 340
reads db1c 15-2d 45-6f 340
reads db45 0 6-8 15-35 57 6d 86 9f b5 ce-e6 3d0-3d1 490 4ab-4c6 747 340
reads db5f 0 6-8 15-2d 57 6d 86 9f b5 ce-e6 3d0-3d1 490 4ab-4c6 340
reads db7b 0 6-8 15-2d 57 6d 86 9f b5 ce 3d0-3d1 490 4ab-4c6 747 340
reads dbbc 0 8 15-2d 57 6d 86 9f 490 4ab-4c6 340
reads dc19 e b5-e6 340
reads dc21 e b5-e6 340
reads dc41 b5 ce 3d0 340
reads dc52 8 3d1 340
reads dc54 3d1 340
reads dc64 0-8 b e 15-41 45 57 6c-a6 b5 cd-ee 132-14b 1a9 2a9 2fa-312 398 3a9 3c4 3e9-401 490 6bc 6d6 704 70e 714 716 71a-71c 723 748 74e 753-754 756-757 75a 75d-75e 770 784 79d 7d6-7ee 340
reads de1c 0-7 74e 340
reads debd 340
reads dec4 340
reads dedd 340
reads dee8 0-1 b 86 6d6 757 75d 340
reads df4b 0 57 6d 86 490 340
reads df8f 340
reads df9a 340
reads dfa1 340
reads dfb0 340
reads dfc1 0-9 15-35 45-e6 eb 3ae 3ff-42d 432-44a 6cc 74e 76a 789-7c0 340
reads e01b 15-35 6d-9e ce-e6 74e 340
reads e02f 15-35 6d-9e ce-e6 74e 340
reads e124 0-2 7-9 15-35 45-e5 3ff-42d 432-44a 6cc 76a 795-7c0 340
reads e143 6d-9e 340
reads e14f ce-e6 340
reads e15b ce-e6 340
reads e163 0-9 15-35 45-e6 eb 3ff-42d 432-44a 6cc 76a 795-7c0 340
reads e18e 15-35 6d-9e ce-e6 3ae 74e 340
reads e1ae 3-8 6c-9d cd-e5 340
reads e1b5 340
reads e1c8 3-8 39-51 6c-9d a5-bd cd-ec 340
reads e22d 0-2 8 6c-9d 3ac-3cf 498-4c5 71a 71c 340
reads e236 0-2 8 6c-9d 3ac-3cf 498-4c5 71a 71c 340
reads e243 0-2 8 6c-9e 3ac-3cf 3d1 498-4c5 71a 71c 340
reads e24c 0-2 8 6c-9e 3ac-3cf 3d1 498-4c5 71a 71c 340
reads e273 0-2 4-8 6c-9d 3ac-3cf 498-4c5 719-733 340
reads e29c 0-2 3ac-3cf 498-4b0 340
reads e325 6-7 4ab-4c5 340
reads e327 6-7 4ab-4c5 340
reads e388 3-8 6c-9d cd-e5 340
reads e39c 3-8 6c-9d cd-e5 340
reads e3e8 3-7 6c-9d cd-e5 1a9 340
reads e3e9 3-7 6c-9d cd-e5 1a9 340
reads e3ec 3-7 6c-9d cd-e5 340
reads e3f0 3-7 6c-9d cd-e5 340
reads e435 0 2 1ff-217 399-3b1 3b9 6e4-6fc 340
reads e4ae 2 340
reads e4dc 8-9 29-41 3b3 3be 3d6 6f2-70a 747 340
reads e54b 0-5 8 ce-e6 10d 10f 3ae 3d1 6e4-6fc 70f 340
reads e5b3 340
reads e5b5 340
reads e5bb 340
reads e5be 340
reads e5c1 340
reads e5c8 2 4-8 6c-9d ce-e6 3ae 3d1 6cc 6e4-6fc 719-733 743 74e 340
reads e686 8-9 29-41 da-f2 3b3 6f2-70a 340
reads e6d2 0-5 7-9 15-2d 39 b5-cd 205-225 3ae 3b9 3ca 3d1 6e4-6fc 340
reads e87d 0-5 8-9 15-35 45-6f 9f-e6 eb-ed ef 109 200-22d 363 36a 3ae 3c4-3dc 6e4-6fc 70e 747 75f 789-7ad 340
reads ebaa 0-5 340
reads ebb2 0-5 340
reads ebb7 6e4-6fc 340
reads ebc1 6e4-6fc 340
reads ebd1 0-5 8 3b1 3bc 3d4 3e7-3ff 6eb-703 74e 340
reads ec46 340
reads ec4a 340
reads ec53 0 9 e 202-21e 3b1-3b2 3bc-3bd 3d4 3f0-408 6eb-703 71c 340
reads eced 9 340
reads ed17 8 3af 3ba 340
reads ed66 8 ce-e6 3ae 3d1 6e4-6fc 340
reads ede1 b5 3b0 3bb 3d3 6ed-705 340
reads eee9 0-5 7 9-a c e 1d 33 45 57 9f 211-235 3ad 3b8 3c4 3d0 6d5 6e4 700 704 70b-70d 711 714 754 781-782 79e 340
reads ef34 0-5 7 a c e 1d 33 45 57 9f 211-235 3ad 3b8 3c4 3d0 6d5 6e4 700 704 70c-70d 711 714 754 781-782 340
reads efa4 0-5 7 226 340
reads efbe 0-5 7 33 3ad 3b8 3c4 6d5 6e4 340
reads efdc 0-5 7 340
reads efec 0 a c 1d 33 45 57 9f 700 704 70c-70d 714 754 781-782 340
reads f062 70d 340
reads f091 754 340
reads f0b0 9 70d 754 340
reads f0e9 e 211-235 6d5 6e4 340
reads f12a 8 85-9d cd-e5 71c 340
reads f131 8 85-9d cd-e5 71c 340
reads f13b 8 85-9d cd-e5 71c 340
reads f148 8 85-9d cd-e5 71c 340
reads f152 0 8 85-9d cd-e5 71c 340
reads f159 0 8 85-9d cd-e5 71c 340
reads f165 0 8 85-9d cd-e5 71c 340
reads f171 85-9d cd-e5 71c 340
reads f180 0 4-8 6c-9d b4-e5 719-733 340
reads f187 0 4-8 6c-9d b4-e5 719-733 340
reads f191 0 4-8 6c-9d b4-e5 719-733 340
reads f19b 0 4-8 6c-9d b4-e5 719-733 340
reads f1a8 340
reads f1af 0 4-8 6c-9d b4-e5 719-733 340
reads f1b6 0 4-8 6c-9d b4-e5 719-733 340
reads f1d7 4-7 6c-9d b4-e5 719-733 340
reads f1f6 4-7 6c-9d 719-733 340
reads f26d 5-7 340
reads f2d0 f0-ff 770 7b0-7bb 7bd-7c1 7c4-7c7 7ca 340
reads f381 340
reads f388 340
reads f38b 340
reads f39f 340
reads f3a6 340
reads f3a9 340
reads f3ad 340
reads f41b f1 ff 7bb 340
reads f4a7 340
reads f571 340
reads f57c f2 fe 7bd-7be 340
reads f667 f0-f9 fd 7b0-7b1 7b3-7ba 7bf 7c1 7c4-7c5 7c7 7ca 340
reads f694 f0-f2 f4-f9 fb-fc 7b0-7b1 7b3-7ba 7c1 7c4-7c5 7c7 7ca 340
reads f8c5 f0 7c4 340
reads f8cb f0 7c4 340
reads f8d8 f4 7b1 340
reads f8f4 f4 7b1 340
psplit 83a0 8
psplit 84c3 8
psplit 92b0 8
psplit 92c8 8
psplit 9508 8
psplit 9595 8
psplit aeea 8
psplit af6f 8
psplit b04a 8
psplit b0e6 8
psplit b21f 8
psplit b624 8
psplit b689 8
psplit b74f 8
psplit b855 8
psplit b9bc 8
psplit ba33 8
psplit ba94 8
psplit bac3 8
psplit bb51 8
psplit bb96 8
psplit bbfe 8
psplit bc27 8
psplit bc30 8
psplit bc36 8
psplit bced 8
psplit bd9b 8
psplit be02 8
psplit be1f 8
psplit be70 8
psplit bf02 8
psplit bf63 8
psplit bf6b 8
psplit bf88 8
psplit bf8c 8
psplit bf92 8
psplit bf96 8
psplit bfb4 8
psplit bfb7 8
psplit c047 8
psplit c226 8
psplit c26c 8
psplit c8d7 8
psplit c905 8
psplit c982 8
psplit ca77 8
psplit caf9 8
psplit cb66 8
psplit cd3c 8
psplit cdbb 8
psplit ce08 8
psplit d071 8
psplit d1bc 8
psplit d1eb 8
psplit d365 8
psplit d6d9 8
psplit d73e 8
psplit d7c4 8
psplit d853 8
psplit d92c 8
psplit d931 8
psplit d948 8
psplit da33 8
psplit dab4 8
psplit db45 8
psplit db5f 8
psplit db7b 8
psplit dbbc 8
psplit dc52 8
psplit dc64 8
psplit dfc1 8
psplit e124 8
psplit e163 8
psplit e1ae 8
psplit e1c8 8
psplit e22d 8
psplit e236 8
psplit e243 8
psplit e24c 8
psplit e273 8
psplit e388 8
psplit e39c 8
psplit e4dc 8
psplit e54b 8
psplit e5c8 8
psplit e686 8
psplit e6d2 8
psplit e87d 8
psplit ebd1 8
psplit ed17 8
psplit ed66 8
psplit f12a 8
psplit f131 8
psplit f13b 8
psplit f148 8
psplit f152 8
psplit f159 8
psplit f165 8
psplit f180 8
psplit f187 8
psplit f191 8
psplit f19b 8
psplit f1af 8
psplit f1b6 8
inline 8e04
inline dfa1
inline df9a
inline dfb0
inline debd
inline bdf6
inline dedd
splitcb ce dd5a dd9c 8 20 d0 e4
splitcb ce dcc4 dd5a 10 20 cf
splity dcc4 dd9c
splitcr eb dcc4 dd9c
psplity e3ec
psplity e3e8
joinexits
splitcr eb df9a dfc1
splitcb 0 df9a dfc1 1 2 3
splitcr eb debd dee8
psplita 9b7d
psplity 9b7d
splitcr 726 92db 92fa
splitcr 6a0 92db 92fa
forkrel 92b0 3
forkrel 92b0 4
track 14
reads 8808 753 75a 75c 75f 770 77a 340 300-33f 341-362
reads 896a 0-1 340 3f8-410 720-721 340 341-362
reads 92b0 14 e7 e8 6a0 71f 725 726 727 728 72a 72b 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760 340
reads 92c8 14 e7 e8 6a0 71f 725 726 727 728 72a 72b 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760 340 341-362
reads 9508 14 e7 e8 6a0 725 726 728 72a 72b 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760 340
reads 9589 72c 340
reads 9595 8 14 e7 e8 6a0 725 726 728 72a 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760 340
reads 9716 0 15-2d 340
reads 98b3 5-6 6a0-6b8 72f-747 340
reads 9939 e7-e8 72c-747 340
reads 994a e-26 340
reads 9b36 0 340
reads 9b7d 6a0-6b8 735 340
reads 9bac e7-e8 72c-747 340
reads 9baf 72f-747 340
reads 9bbb e7-e8 72c-744 340
reads 9bcb 726 340
reads 9bd3 7 340
reads 9be1 340
reads c787 ce-e6 340
psplit 8808 75f
psplita 92c8
psplit 92c8 71f
psplitifa 92c8 3,7 e7 e8 6a0 725 726 727 728 72a 72b 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760
psplitifa 92c8 0,4 6a0 725 726
psplit 9508 e7 e8 6a0 725 726 728 72a 72b 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760
psplit 9589 72c
psplit 9595 e7 e8 6a0 725 726 728 72a 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760
psplit 98b3 6a0 72f 730 731 732 734 741 742 743
psplit 9939 e7 e8 72c 72d 72e 72f 730 731 732 734 741 742 743
psplit 9b7d 6a0
psplit 9bac e7 e8 72c 72d 72e 72f 730 731 732 734 741 742 743
psplit 9baf 72f 730 731 732 734 741 742 743
psplit 9bbb e7 e8 72c 72d 72e 72f 730 731 732 734 741 742 743
psplit 9bcb 726
track e7
track e8
track 6a0
track 725
track 726
track 727
track 728
track 72a
track 72b
track 72c
track 72d
track 72e
track 72f
track 730
track 731
track 732
track 734
track 741
track 742
track 743
track 74e
track 75d
track 75f
track 760
track 71f
track 0 8
track 729
track 745
pnox 9508
pnox 92c8
splitcr 72a 9282 9cff
splitcr 72b 9282 9cff
splitcr 72c 9282 9cff
splitcr 728 9282 9cff
splitcr 729 9282 9cff
splitcr 0 9282 9cff
splitcr 7 9282 9cff
splitcr 1 88d0 8943
splitcr 4 88d0 8943
splitcr 5 88d0 8943
splita 92b0 94d2
splita 9504 9b7c
splita 9bac 9cff
splity 9282 94d2
splity 9504 9b7c
splity 9bac 9cff
maxboxes 3FFFFF
max 8000000
writers 92c8 896a 8808
track 341 362
track 773
splitcr 340 92c7 92c7
splitcr 340 af92 af92
splitcr 340 92bf 92c7
forkterm 8808 5
splity 881b 889c
track 301 33f
psplitx d853 16
forkx d853 16
psplitx dfc1 16
forkx dfc1 16
psplitx da33 16
forkx da33 16
psplitx d795 16
forkx d795 16
psplitx e01b 16
forkx e01b 16
"

end Smb.Level.Play
