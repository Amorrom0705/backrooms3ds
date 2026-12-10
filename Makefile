# Backrooms: El tio Raul - Nintendo 3DS (.3dsx para Homebrew Launcher)
# Requiere devkitPro con devkitARM y libctru:  https://devkitpro.org/wiki/Getting_Started
#   (dkp-pacman -S 3ds-dev)
ifeq ($(strip $(DEVKITPRO)),)
$(error Define DEVKITPRO, p. ej.: export DEVKITPRO=/opt/devkitpro)
endif
export DEVKITARM ?= $(DEVKITPRO)/devkitARM
export PATH := $(DEVKITPRO)/tools/bin:$(DEVKITARM)/bin:$(PATH)

TARGET  := backrooms3ds
CTRULIB := $(DEVKITPRO)/libctru
ARCH    := -march=armv6k -mtune=mpcore -mfloat-abi=hard -mtp=soft
CFLAGS  := -std=gnu11 -O2 -g -Wall -ffunction-sections -fomit-frame-pointer -mword-relocations $(ARCH) -D__3DS__ -I$(CTRULIB)/include -I.
LDFLAGS := -specs=3dsx.specs -g $(ARCH) -Wl,--gc-sections -L$(CTRULIB)/lib
LIBS    := -lctru -lm

all: $(TARGET).3dsx

$(TARGET).elf: main.c font.h
	arm-none-eabi-gcc $(CFLAGS) $< -o $@ $(LDFLAGS) $(LIBS)

$(TARGET).smdh: icon.png
	smdhtool --create "Backrooms: El tio Raul" "Escapa de las Backrooms. Tu tio Raul te persigue." "Claude" icon.png $@

$(TARGET).3dsx: $(TARGET).elf $(TARGET).smdh
	3dsxtool $< $@ --smdh=$(TARGET).smdh

clean:
	rm -f $(TARGET).elf $(TARGET).smdh $(TARGET).3dsx

.PHONY: all clean
